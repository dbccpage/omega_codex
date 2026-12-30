import Gln.GaussianModel.Foundations.ArtinReciprocity.Main
import Gln.GaussianModel.Foundations.Hecke.Frobenius

noncomputable section
namespace Takagi
open GaussianFoundations.Artin NumberField Ideal Filter
open scoped IsMulCommutative Pointwise
variable {K E M A B : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Field M] [NumberField M] [CommMonoid A] [CommGroup B] {r s : ℕ}
  {f : Ideal (𝓞 K) → A} {ψ : Ideal (𝓞 K) → B} {𝔞 : Ideal (𝓞 K)}

variable (K) in
def away : Filter (Ideal (𝓞 K)) where
  sets := {S | ∃ r > 0, ∀ 𝔞, Away r 𝔞 → 𝔞 ∈ S}
  univ_sets := ⟨1, by simp⟩
  sets_of_superset := fun ⟨r, p, h⟩ l => ⟨r, p, fun _ a => l (h _ a)⟩
  inter_sets := fun ⟨r, p, h⟩ ⟨s, q, k⟩ => ⟨r * s, Nat.mul_pos p q, fun _ a => ⟨h _ (a.dvd (by simp)), k _ (a.dvd (by simp))⟩⟩

theorem eventually_away (p : 0 < r) : ∀ᶠ 𝔞 in away K, Away r 𝔞 := ⟨r, p, fun _ => id⟩

theorem eventually_notMem {a : 𝓞 K} (n : a ≠ 0) : ∀ᶠ 𝔞 in away K, 𝔞 ≠ ⊤ → a ∉ 𝔞 :=
  ⟨(span {a}).absNorm, Nat.pos_of_ne_zero (by simpa), fun 𝔞 h t m => h.notMem t (𝔞.span_singleton_le_iff_mem.2 m (absNorm_mem _))⟩

theorem tendsto_under [Algebra K M] : Tendsto (under (𝓞 K)) (away M) (away K) :=
  fun _ ⟨r, p, h⟩ => ⟨r, p, fun _ a => h _ ((away_relNorm.2 a).mono (relNorm_le_comap ..))⟩

theorem _root_.GaussianFoundations.Artin.Ray.eventually (h : Ray r f) : ∀ᶠ 𝔞 in away K, Away r 𝔞 := eventually_away h.one_lt.pos

theorem _root_.GaussianFoundations.Artin.Ray.frequently (h : Ray r f) (a : Away r 𝔞) : ∃ᶠ 𝔭 in away K, 𝔭.absNorm.Prime ∧ f 𝔭 = f 𝔞 := fun ⟨s, p, k⟩ =>
  let ⟨𝔭, prime, l, _, e⟩ := h.exists_prime a s; k 𝔭 (Nat.coprime_of_lt_prime p.ne' l prime) ⟨prime, e⟩

theorem _root_.GaussianFoundations.Artin.Ray.all (h : Ray r f) {P : A → Prop} (k : ∀ᶠ 𝔭 in away K, 𝔭.absNorm.Prime → P (f 𝔭)) (a : Away r 𝔞) : P (f 𝔞) :=
  let ⟨_, ⟨prime, e⟩, k⟩ := ((h.frequently a).and_eventually k).exists; e ▸ k prime

theorem exists_factor (hf : Ray r f) (hψ : Ray s ψ) (h : ∀ᶠ 𝔭 in away K, 𝔭.absNorm.Prime → f 𝔭 = 1 → ψ 𝔭 = 1) :
    ∃ χ : A → B, (∀ x ∈ hf.range, ∀ y ∈ hf.range, χ (x * y) = χ x * χ y) ∧ ∀ᶠ 𝔞 in away K, χ (f 𝔞) = ψ 𝔞 := by
  have p := Nat.mul_pos hf.one_lt.pos hψ.one_lt.pos
  have f' := hf.mono (dvd_mul_right r s) p
  have ψ' := hψ.mono (dvd_mul_left s r) p
  have one {𝔞} : Away (r * s) 𝔞 → f 𝔞 = 1 → ψ 𝔞 = 1 := (f'.prod ψ').all (𝔞 := 𝔞) (P := fun x => x.1 = 1 → x.2 = 1) h
  obtain ⟨χ, e⟩ : ∃ χ : A → B, ∀ 𝔞 : {𝔞 : Ideal (𝓞 K) // Away (r * s) 𝔞}, χ (f 𝔞) = ψ 𝔞 := ⟨_, Function.FactorsThrough.extend_apply (f := f ∘ Subtype.val) (g := ψ ∘ Subtype.val) (by
    rintro ⟨𝔞, a⟩ ⟨𝔟, b⟩ (e : f 𝔞 = f 𝔟)
    obtain ⟨⟨_, 𝔠, c, rfl⟩, k⟩ := (f'.isUnit ⟨_, 𝔞, a, rfl⟩).exists_right_inv
    replace k : f 𝔞 * f 𝔠 = 1 := congr($k.1)
    refine mul_right_cancel (?_ : ψ 𝔞 * ψ 𝔠 = ψ 𝔟 * ψ 𝔠)
    rw [← ψ'.mul a c, ← ψ'.mul b c, one (a.mul c) (by rwa [← f'.mul a c] at k), one (b.mul c) (by rwa [e, ← f'.mul b c] at k)]) 1⟩
  rw [Subtype.forall] at e
  have le : ∀ x ∈ hf.range, x ∈ f'.range := fun _ ⟨_, a, e⟩ => e ▸ hf.all (f'.eventually.mono fun _ a _ => ⟨_, a, rfl⟩) a
  refine ⟨χ, fun x u y v => ?_, _, p, e⟩
  obtain ⟨⟨_, a, rfl⟩, _, b, rfl⟩ := And.intro (le x u) (le y v)
  rw [← f'.mul a b, e _ a, e _ b, e _ (Away.mul a b), ψ'.mul a b]

section
variable [Algebra K M] [IsGalois K M]

theorem exists_above (prime : 𝔞.IsMaximal) : ∃ P : Ideal (𝓞 M), P.IsMaximal ∧ P.under (𝓞 K) = 𝔞 ∧ ∃ g : Gal(M/K), IsArithFrobAt (𝓞 K) g P :=
  let ⟨P, m, l⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) 𝔞; ⟨P, m, l.1.symm, exists_frob K P⟩

theorem eventually_above {Q : Ideal (𝓞 M) → Prop} : (∀ᶠ P in away M, Q P) →
    ∀ᶠ 𝔭 in away K, 𝔭.IsMaximal → ∃ P, Q P ∧ P.IsMaximal ∧ P.under (𝓞 K) = 𝔭 ∧ ∃ g : Gal(M/K), IsArithFrobAt (𝓞 K) g P :=
  fun ⟨r, p, h⟩ => ⟨r, p, fun _ a m => (exists_above m).imp fun _ k => ⟨h _ (a.map.mono (map_le_iff_le_comap.2 k.2.1.ge)), k⟩⟩

theorem frob_restrict [Algebra K E] [Algebra E M] [IsScalarTower K E M] [IsGalois K E] {g : Gal(M/K)} {P : Ideal (𝓞 M)} (h : IsArithFrobAt (𝓞 K) g P) :
    IsArithFrobAt (𝓞 K) (g.restrictNormalHom E) (P.under (𝓞 E)) := frob_iff.2 fun x => by
  rw [under_under, Ideal.mem_comap, map_sub, map_pow]
  convert frob_iff.1 h (algebraMap _ _ x) using 2
  exact RingOfIntegers.ext (g.restrictNormal_commutes E x)

theorem prime_frob {g : Gal(M/K)} {P : Ideal (𝓞 M)} [P.IsMaximal] {p : ℕ} (prime : p.Prime) :
    (P.under (𝓞 K)).absNorm = p ∧ IsArithFrobAt (𝓞 K) g P ↔ ↑p ∈ P ∧ ∀ x, g • x - x ^ p ∈ P :=
  ⟨fun ⟨e, h⟩ => e ▸ ⟨by simpa using Ideal.mem_comap.1 (P.under (𝓞 K)).absNorm_mem, h⟩, fun h => (GaussianFoundations.HeckeCharacters₂.frob_iff prime h.1 g).1 h.2⟩

private theorem cyclic [IsCyclic Gal(M/K)] (g : Gal(M/K)) : ∃ᶠ P in away M, P.IsMaximal ∧ (P.under (𝓞 K)).absNorm.Prime ∧ IsArithFrobAt (𝓞 K) g P := fun no => by
  obtain ⟨r, art, h, frob⟩ := exists_ray_isFrob K M
  obtain ⟨s, B, _, ψ, k, norms, card⟩ := first_inequality K M
  obtain ⟨χ, -, e⟩ := exists_factor h k (by
    filter_upwards [h.eventually, eventually_above (M := M) (eventually_away k.one_lt.pos)] with 𝔭 a above prime one
    obtain ⟨P, b, m, rfl, g, f⟩ := above (isMaximal_of_prime prime)
    obtain rfl := one.symm.trans (frob P g m a f)
    rw [← relNorm_eq_under f, norms P b])
  have sub : ψ '' {𝔞 | Away s 𝔞} ⊆ χ '' {g}ᶜ := Set.image_subset_iff.2 fun _ => k.all (P := (· ∈ χ '' {g}ᶜ)) (by
    filter_upwards [h.eventually, e, eventually_above no] with 𝔭 a e above prime
    obtain ⟨P, b, m, rfl, g', f⟩ := above (isMaximal_of_prime prime)
    exact ⟨g', fun c => b ⟨m, prime, c ▸ f⟩, frob P g' m a f ▸ e⟩)
  exact (card.trans ((Set.ncard_le_ncard sub).trans Set.ncard_image_le)).not_gt (Set.ncard_lt_card (by simp))

theorem chebotarev (g : Gal(M/K)) : ∃ᶠ P in away M, P.IsMaximal ∧ (P.under (𝓞 K)).absNorm.Prime ∧ IsArithFrobAt (𝓞 K) g P := by
  let e := IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers g)
  have := isCyclic_of_surjective e e.surjective
  refine (cyclic (e ⟨g, Subgroup.mem_zpowers g⟩)).mono fun P ⟨m, prime, h⟩ => ?_
  obtain ⟨k, h⟩ := (prime_frob (g := g) (P := P) prime).2 ((prime_frob prime).1 ⟨rfl, h⟩ :)
  exact ⟨m, k ▸ prime, h⟩

def Matches (χ : Gal(M/K) →* B) (ψ : Ideal (𝓞 K) → B) : Prop := ∀ᶠ P in away M, P.IsMaximal → ∀ g, IsArithFrobAt (𝓞 K) g P → ψ (P.under (𝓞 K)) = χ g

theorem reciprocity (χ : Gal(M/K) →* B) [IsCyclic (Gal(M/K) ⧸ χ.ker)] : ∃ r ψ, Ray r ψ ∧ Matches χ ψ := by
  let e := IsGalois.normalAutEquivQuotient χ.ker
  have := isCyclic_of_surjective e e.surjective
  obtain ⟨r, art, h, frob⟩ := exists_ray_isFrob K (IntermediateField.fixedField χ.ker)
  refine ⟨r, _, h.comp ((QuotientGroup.kerLift χ).comp e.symm.toMonoidHom), (tendsto_under.eventually h.eventually).mono fun P a m g f => ?_⟩
  have := frob (P.under _) (e g) inferInstance (by rwa [under_under]) (frob_restrict f)
  rw [under_under] at this; simp [this]

theorem exists_matches (h : Ray r ψ)
    (one : ∀ᶠ P in away M, P.IsMaximal → (P.under (𝓞 K)).absNorm.Prime → ∀ g ∈ commutator Gal(M/K), IsArithFrobAt (𝓞 K) g P → ψ (P.under (𝓞 K)) = 1) :
    ∃ χ : Gal(M/K) →* B, Matches χ ψ := by
  choose s f ray same using fun χ : Gal(M/K) →* ℂˣ =>
    have := isCyclic_of_injective_ringHom ((Units.coeHom ℂ).comp (QuotientGroup.kerLift χ)) (Units.val_injective.comp (QuotientGroup.kerLift_injective χ))
    reciprocity χ
  have := Fintype.ofFinite (Gal(M/K) →* ℂˣ)
  replace ray χ := (ray χ).mono (Finset.dvd_prod_of_mem s (Finset.mem_univ χ)) (Finset.prod_pos fun χ _ => (ray χ).one_lt.pos)
  have art : Ray (∏ χ, s χ) fun 𝔞 χ => f χ 𝔞 := ⟨(ray 1).one_lt, fun a b => funext fun χ => (ray χ).mul a b, fun a b => funext fun χ => (ray χ).ray a b⟩
  replace same := eventually_all.2 same
  obtain ⟨χ, mul, e⟩ := exists_factor art h ((eventually_above (one.and same)).mono fun 𝔭 b prime z => by
    obtain ⟨P, ⟨one, same⟩, m, rfl, g, k⟩ := b (isMaximal_of_prime prime)
    refine one m prime g ((QuotientGroup.eq_one_iff g).1 (by_contra fun n => ?_)) k
    obtain ⟨χ, n⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Abelianization Gal(M/K)) ℂ n
    exact n ((same (χ.comp Abelianization.of) m g k).symm.trans (congrFun z _)))
  have onto (g : Gal(M/K)) : (· g) ∈ art.range :=
    let ⟨P, ⟨m, _, k⟩, e, a⟩ := ((chebotarev g).and_eventually (same.and (tendsto_under.eventually art.eventually))).exists; ⟨_, a, funext (e · m g k)⟩
  exact ⟨.mk' (fun g => χ (· g)) fun a b => by simpa using! mul _ (onto a) _ (onto b),
    (same.and (tendsto_under.eventually e)).mono fun P ⟨same, e⟩ m g k => e.symm.trans (congrArg χ (funext (same · m g k)))⟩

end

def Arises (ψ : Ideal (𝓞 K) → B) : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : IsGalois K M) (χ : Gal(M/K) →* B), IsGalois ℚ M ∧ Matches χ ψ

theorem Arises.descend [Algebra K E] [IsGalois K E] [IsCyclic Gal(E/K)] (ray : Ray r ψ) (h : Arises fun 𝔞 : Ideal (𝓞 E) => ψ (relNorm (𝓞 K) 𝔞)) : Arises ψ := by
  obtain ⟨M, _, _, _, _, χ, gal, h⟩ := h
  let : Algebra K M := ((algebraMap E M).comp (algebraMap K E)).toAlgebra
  have : IsScalarTower K E M := .of_algebraMap_eq' rfl
  have := IsGalois.tower_top_of_isGalois ℚ K M
  let ι : Gal(M/E) →* Gal(M/K) := .mk' (·.restrictScalars K) fun _ _ => rfl
  let π : Gal(M/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have exact g : g ∈ π.ker ↔ ∃ h, ι h = g := ⟨fun (e : π g = 1) => ⟨⟨g.toEquiv, g.map_mul', g.map_add', fun x => (g.restrictNormal_commutes E x).symm.trans congr(algebraMap E M ($e x))⟩, rfl⟩,
    fun ⟨h, e⟩ => AlgEquiv.ext fun x => (algebraMap E M).injective ((g.restrictNormal_commutes E x).trans (e ▸ h.commutes x))⟩
  replace h : ∀ᶠ P in away M, P.IsMaximal → (P.under (𝓞 K)).absNorm.Prime → ∀ g, IsArithFrobAt (𝓞 K) (ι g) P → ψ (P.under (𝓞 K)) = χ g := h.mono fun P h m prime g k => by
    obtain ⟨e, k⟩ := (prime_frob (g := g) (P := P) prime).2 ((prime_frob prime).1 ⟨rfl, k⟩ :)
    refine .trans (congrArg ψ ((isMaximal_of_prime (by rwa [absNorm_relNorm, e])).eq_of_le IsPrime.ne_top' ?_).symm) (h m g k)
    exact (relNorm_le_comap ..).trans (under_under _).le
  have conj g a : ∃ b, ι b = g * ι a * g⁻¹ ∧ χ b = χ a := ((exact _).1 (π.normal_ker.conj_mem _ ((exact _).2 ⟨a, rfl⟩) g)).imp fun b e => by
    obtain ⟨s, p, h⟩ := h
    obtain ⟨P, ⟨m, prime, k⟩, w⟩ := ((chebotarev (ι a)).and_eventually (eventually_away p)).exists
    rw [← h P w m prime a k, ← h (g • P) (w.smul g) (map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ (𝓞 M) g)) (by rwa [under_smul]) b (e ▸ k.conj g), under_smul]
    exact ⟨e, rfl⟩
  let N := χ.ker.map ι
  have : N.Normal := ⟨fun _ ⟨a, k, e⟩ g => (conj g a).imp fun _ h => ⟨h.2.trans k, e ▸ h.1⟩⟩
  have comm := (QuotientGroup.lift N π fun g ⟨a, _, e⟩ => (exact g).2 ⟨a, e⟩).isMulCommutative_of_isCyclic_of_ker_le_center <| QuotientGroup.forall_mk.2 fun a m =>
    Subgroup.mem_center_iff.2 <| QuotientGroup.forall_mk.2 fun g => by
      obtain ⟨a, rfl⟩ := (exact a).1 m
      obtain ⟨b, e, k⟩ := conj g a
      exact mul_inv_eq_iff_eq_mul.1 (QuotientGroup.eq.2 ⟨b⁻¹ * a, by simp [k], by simp [e]⟩)
  obtain ⟨χ', k⟩ := exists_matches ray (h.mono fun P h m prime g c k => by
    obtain ⟨a, e, rfl⟩ := Subgroup.Normal.quotient_commutative_iff_commutator_le.1 comm c
    exact (h m prime a k).trans e)
  exact ⟨M, _, _, _, _, χ', gal, k⟩

end Takagi
