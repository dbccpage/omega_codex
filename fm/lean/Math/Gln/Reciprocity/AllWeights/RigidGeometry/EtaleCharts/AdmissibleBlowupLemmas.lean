import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.Defs

set_option maxHeartbeats 200000

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

namespace Blowup

theorem eq_zero_of_prime_pow_mul_eq_zero {A : Type} [CommRing A] (tf : ∀ x : A, (p : A) * x = 0 → x = 0) (n : ℕ) (x : A)
    (hx : (p : A) ^ n * x = 0) : x = 0 := by
  induction n with
  | zero => simpa using hx
  | succ n ih => exact ih (tf _ (by rw [← hx]; ring))

theorem dvd_of_mem_span {A ι : Type} [CommRing A] {f : ι → A} {g x : A} (h : ∀ i, g ∣ f i)
    (mem : x ∈ Ideal.span (Set.range f)) : g ∣ x := by
  rw [← Ideal.mem_span_singleton]
  refine Ideal.span_le.2 ?_ mem
  rintro _ ⟨i, rfl⟩
  exact Ideal.mem_span_singleton.2 (h i)

theorem exists_gcd {A : Type} [CommRing A] (h : Valuative p A) (k m : ℕ) (f : Fin m → A) :
    ∃ (e : Fin m → A) (G : A), OrthogonalIdempotents e ∧ G ∣ (p : A) ^ k ∧ (∀ i, G ∣ f i) ∧
      (∀ i, e i * G = e i * f i) ∧ (1 - ∑ i, e i) * G = (1 - ∑ i, e i) * p ^ k := by
  induction m with
  | zero => exact ⟨0, p ^ k, ⟨fun i => i.elim0, fun i => i.elim0⟩, dvd_rfl, fun i => i.elim0, fun i => i.elim0, rfl⟩
  | succ m ih =>
    obtain ⟨e, G, he, hG, hf, h1, h2⟩ := ih fun i => f i.succ
    obtain ⟨u, hu, ⟨c, hc⟩, ⟨c', hc'⟩⟩ := h.td (f 0) G k hG
    have huu : u * u = u := hu
    have hGG : u * G + (1 - u) * f 0 ∣ G := ⟨u + (1 - u) * c', by
      linear_combination (1 - u) * hc' + (-2 * G + G * c' + f 0 - f 0 * c') * huu⟩
    have hG0 : u * G + (1 - u) * f 0 ∣ f 0 := ⟨u * c + (1 - u), by
      linear_combination u * hc + (-2 * f 0 + f 0 * c + G - G * c) * huu⟩
    refine ⟨Fin.cons (1 - u) fun i => u * e i, u * G + (1 - u) * f 0, ⟨fun i => ?_, fun i j hij => ?_⟩,
      hGG.trans hG, fun i => ?_, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact hu.one_sub
      · exact hu.mul (he.idem i)
    · revert hij
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
      · exact absurd rfl hij
      · simp only [Fin.cons_zero, Fin.cons_succ]
        linear_combination (-e j) * huu
      · simp only [Fin.cons_zero, Fin.cons_succ]
        linear_combination (-e i) * huu
      · simp only [Fin.cons_succ]
        have : e i * e j = 0 := he.ortho fun hh => hij (congrArg _ hh)
        linear_combination u * u * this
    · exact Fin.cases hG0 (fun i => hGG.trans (hf i)) i
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        linear_combination (f 0 - G) * huu
      · simp only [Fin.cons_succ]
        linear_combination u * h1 i + e i * (G - f 0) * huu
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
      linear_combination u * h2 + (1 - ∑ i, e i) * (G - f 0) * huu

section Chart

variable {S : Type} [CommRing S] {m b : ℕ} (f : Fin m → S) (l : Fin m)

variable (p) in
def ratio (i : Fin m) : Localization.Away ((p : S) * f l) :=
  algebraMap S _ (p * f i) * IsLocalization.Away.invSelf ((p : S) * f l)

theorem mul_ratio (i : Fin m) : algebraMap S _ (f l) * ratio p f l i = algebraMap S _ (f i) := by
  have := IsLocalization.Away.mul_invSelf (S := Localization.Away ((p : S) * f l)) ((p : S) * f l)
  simp only [ratio, map_mul] at this ⊢
  linear_combination algebraMap S (Localization.Away ((p : S) * f l)) (f i) * this

variable (p) in
abbrev chart : Subalgebra S (Localization.Away ((p : S) * f l)) := Algebra.adjoin S (Set.range (ratio p f l))

theorem map_dvd_pow {B : Type} [CommRing B] (mem : (p : S) ^ b ∈ Ideal.span (Set.range f)) (z : S →+* B)
    (hz : ∀ i, z (f l) ∣ z (f i)) : z (f l) ∣ (p : B) ^ b := by
  refine dvd_of_mem_span hz ?_
  have := Ideal.mem_map_of_mem z mem
  rwa [Ideal.map_span, ← Set.range_comp, map_pow, map_natCast] at this

theorem isLocalization (mem : (p : S) ^ b ∈ Ideal.span (Set.range f)) :
    IsLocalization.Away (p : chart p f l) (Localization.Away ((p : S) * f l)) := by
  obtain ⟨c, hc⟩ := map_dvd_pow f l mem (algebraMap S (chart p f l)) fun i =>
    ⟨⟨ratio p f l i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, Subtype.ext (mul_ratio f l i).symm⟩
  have hc' := congrArg (algebraMap (chart p f l) (Localization.Away ((p : S) * f l))) hc
  rw [map_mul, map_pow, map_natCast, ← IsScalarTower.algebraMap_apply] at hc'
  refine IsLocalization.Away.mk _ ?_ (fun x => ?_) fun a a' h => ⟨0, by rw [Subtype.ext h]⟩
  · have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ((p : S) * f l)) ((p : S) * f l)
    rw [map_mul, map_natCast] at this
    rw [map_natCast]
    exact isUnit_of_mul_isUnit_left this
  · obtain ⟨n, s, hs⟩ := IsLocalization.Away.surj ((p : S) * f l) x
    refine ⟨(b + 1) * n, algebraMap S _ s * c ^ n, ?_⟩
    rw [map_mul, map_natCast] at hs
    rw [map_mul, map_natCast, map_pow, ← IsScalarTower.algebraMap_apply, ← hs, pow_mul, pow_succ, hc']
    ring

theorem exists_lift (mem : (p : S) ^ b ∈ Ideal.span (Set.range f)) {B : Type} [CommRing B]
    (tf : ∀ x : B, (p : B) * x = 0 → x = 0) (z : S →+* B) (hz : ∀ i, z (f l) ∣ z (f i)) :
    ∃ y : chart p f l →+* B, y.comp (algebraMap S _) = z := by
  let j := algebraMap B (Localization.Away (p : B))
  have inj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (p : B)) _ x).1 hx
    exact eq_zero_of_prime_pow_mul_eq_zero tf n x hn
  have hp : IsUnit (j p) := IsLocalization.Away.algebraMap_isUnit _
  have hf : IsUnit (j (z (f l))) :=
    isUnit_of_dvd_unit (map_dvd j (map_dvd_pow f l mem z hz)) (by rw [map_pow]; exact hp.pow b)
  have hu : IsUnit ((j.comp z) (p * f l)) := by
    rw [RingHom.comp_apply, map_mul, map_mul, map_natCast z]
    exact hp.mul hf
  let ψ : Localization.Away ((p : S) * f l) →+* Localization.Away (p : B) := IsLocalization.Away.lift _ hu
  have hψ : ∀ s, ψ (algebraMap S _ s) = j (z s) := fun s => IsLocalization.Away.lift_eq _ hu s
  have hr : ∀ x ∈ chart p f l, ψ x ∈ j.range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hz i
      refine ⟨c, hf.mul_left_cancel ?_⟩
      rw [← map_mul, ← hc, ← hψ, ← hψ, ← map_mul, mul_ratio]
    | algebraMap s => exact ⟨z s, (hψ s).symm⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let ε : B ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun a a' h => inj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  refine ⟨ε.symm.toRingHom.comp ((ψ.comp (chart p f l).val.toRingHom).codRestrict _ fun x => hr x.1 x.2),
    RingHom.ext fun s => ?_⟩
  exact ε.symm_apply_eq.2 (Subtype.ext (hψ s))

end Chart

end Blowup

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
