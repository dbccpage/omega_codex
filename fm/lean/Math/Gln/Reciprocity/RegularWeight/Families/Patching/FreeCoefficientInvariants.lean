import Gln.Reciprocity.RegularWeight.Algebra.Patching.TruncatedPowerSeries
import Gln.Reciprocity.RegularWeight.Algebra.Patching.NilpotentTwist
import Gln.Reciprocity.RegularWeight.Families.Patching.TaylorWilesLevel
section

namespace ChangeOfWeight.FreeInvariantsDescent
open NormFunctor NormFunctor.PatchingPushPull

variable {A : Type} [CommRing A]

theorem filtAnti {𝔫 : Ideal A} {ϖ : A} {v r b : ℕ} (Φ : Filt 𝔫 ϖ v r b) (i : ℕ) (hi : i < r) :
    Φ.F (i + 1) ≤ Φ.F i := by
  rw [Φ.step i hi]; exact le_sup_left

theorem filtLe {𝔫 : Ideal A} {ϖ : A} {v r b : ℕ} (Φ : Filt 𝔫 ϖ v r b) (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ r) :
    Φ.F i ≤ Φ.F 1 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; exact le_rfl
    · exact (filtAnti Φ i (by omega)).trans (ih (by omega) (by omega))

theorem muMem {𝔫 : Ideal A} {ϖ : A} {v r b : ℕ} (Φ : Filt 𝔫 ϖ v r b) (i : ℕ) (hi : i < r) : Φ.μ i ∈ Φ.F i := by
  rw [Φ.step i hi]; exact Ideal.mem_sup_right (Ideal.subset_span rfl)

theorem keyN {κ W : Type} {𝔫 : Ideal A} {ϖ : A} {v r b c : ℕ} (Φ : Filt 𝔫 ϖ v r b) (hc : c + r * v ≤ b)
    (hr : 1 ≤ r) (G : W → (κ →₀ A) →ₗ[A] (κ →₀ A)) (D : Submodule A (κ →₀ A)) (hD : ∀ w, ∀ d ∈ D, G w d = d)
    (inv : ∀ 𝔠 𝔠' : Ideal A, 𝔫 ≤ 𝔠 → 𝔫 ≤ 𝔠' → (∀ x, 2 * x ∈ 𝔠 → x ∈ 𝔠') → ∀ z,
      (∀ w, G w z - z ∈ (𝔠 • ⊤ : Submodule A (κ →₀ A))) → ∃ d ∈ D, z - d ∈ (𝔠' • ⊤ : Submodule A (κ →₀ A)))
    (y : κ →₀ A) (hy : ∀ w, G w y = y) (hy1 : y ∈ (Φ.F 1 • ⊤ : Submodule A (κ →₀ A))) :
    ∃ d ∈ Φ.F 1 • D, y - d ∈ (Ideal.span {ϖ ^ c} • ⊤ : Submodule A (κ →₀ A)) := by
  have main : ∀ i e, 1 ≤ i → i + e = r → ∃ d ∈ Φ.F 1 • D,
      y - d ∈ ((Φ.F i ⊔ Ideal.span {ϖ ^ (c + e * v)}) • ⊤ : Submodule A (κ →₀ A)) := by
    intro i
    induction i with
    | zero => intro e h; omega
    | succ i ih =>
      intro e h1 he
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        exact ⟨0, zero_mem _, by simpa using Submodule.smul_mono le_sup_left le_rfl hy1⟩
      obtain ⟨d, hd, h⟩ := ih (e + 1) h0 (by omega)
      have hi : i < r := by omega
      have hle : c + e * v + v ≤ b := by
        have : (e + 1) * v ≤ r * v := Nat.mul_le_mul_right _ (by omega)
        rw [add_mul] at this; omega
      rw [show c + (e + 1) * v = c + e * v + v by ring, Φ.step i hi, sup_right_comm,
        Submodule.sup_smul] at h
      obtain ⟨t, ht, q, hq, e1⟩ := Submodule.mem_sup.1 h
      rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hq
      obtain ⟨z, -, rfl⟩ := hq
      have hdD : d ∈ D := Submodule.smul_le_right hd
      have hz : ∀ w, G w z - z ∈ ((𝔫 ⊔ Ideal.span {ϖ ^ (c + e * v + v)}) • ⊤ : Submodule A (κ →₀ A)) := by
        intro w
        have e2 : Φ.μ i • (G w z - z) = t - G w t := by
          have e3 : G w (t + Φ.μ i • z) = t + Φ.μ i • z := by rw [e1, map_sub, hy, hD w d hdD]
          rw [map_add, map_smul] at e3
          rw [smul_sub, sub_eq_sub_iff_add_eq_add, add_comm]
          exact e3
        have h3 := Submodule.mem_map_of_mem (f := G w) ht
        rw [Submodule.map_smul''] at h3
        have h4 := sub_mem ht (Submodule.smul_mono le_rfl le_top h3)
        rw [← e2, coord] at h4
        rw [coord]
        intro k
        exact Φ.sat i hi _ _ (by simpa using h4 k)
      obtain ⟨d', hd', h'⟩ := inv _ (𝔫 ⊔ Ideal.span {ϖ ^ (c + e * v)}) le_sup_left le_sup_left
        (fun x hx => Φ.two _ x hle hx) z hz
      refine ⟨d + Φ.μ i • d', add_mem hd (Submodule.smul_mem_smul
        (filtLe Φ i h0 hi.le (muMem Φ i hi)) hd'), ?_⟩
      have e4 : y - (d + Φ.μ i • d') = t + Φ.μ i • (z - d') := by
        rw [← sub_sub, ← e1, smul_sub]; abel
      rw [e4]
      refine add_mem (Submodule.smul_mono (sup_le_sup_left ?_ _) le_rfl ht) ?_
      · rw [Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow _ (by omega)
      · rw [coord] at h' ⊢
        intro k
        obtain ⟨p, hp, q, hq, e5⟩ := Submodule.mem_sup.1 (h' k)
        rw [Finsupp.smul_apply, ← e5, smul_eq_mul, mul_add]
        exact add_mem (Ideal.mem_sup_left (Φ.mul i hi p hp)) (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hq))
  simpa [Φ.bot] using main r 0 hr rfl

theorem filtOne [IsLocalRing A] {𝔫 : Ideal A} {ϖ : A} {v r b : ℕ} (Φ : Filt 𝔫 ϖ v r b) (hn : 𝔫 ≠ ⊤) :
    1 ≤ r ∧ Φ.F 1 ≤ 𝔫 ∧ 𝔫 ≤ Φ.F 1 := by
  have hr : 1 ≤ r := by
    by_contra h
    obtain rfl : r = 0 := by omega
    have := Φ.bot; rw [Φ.top] at this
    exact hn (by rw [eq_top_iff, this]; exact bot_le)
  refine ⟨hr, ?_⟩
  have hs : ∀ a, Φ.μ 0 * a ∈ Φ.F 1 → a ∈ 𝔫 := by
    intro a ha
    have := Φ.sat 0 (by omega) b a (by
      rw [Ideal.span_singleton_eq_bot.2 Φ.zero, sup_bot_eq]; exact ha)
    rwa [Ideal.span_singleton_eq_bot.2 Φ.zero, sup_bot_eq] at this
  refine ⟨fun x hx => hs x (Ideal.mul_mem_left _ _ hx), ?_⟩
  have hF1 : Φ.F 1 ≠ ⊤ := fun h => hn (eq_top_iff.2 fun a _ => hs a (by rw [h]; trivial))
  have hu : IsUnit (Φ.μ 0) := by
    by_contra hu
    have h2 : Φ.F 0 ≤ IsLocalRing.maximalIdeal A := by
      rw [Φ.step 0 (by omega)]
      exact sup_le (IsLocalRing.le_maximalIdeal hF1)
        ((Ideal.span_singleton_le_iff_mem _).2 ((IsLocalRing.mem_maximalIdeal _).2 hu))
    rw [Φ.top] at h2
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (eq_top_iff.2 h2)
  intro x hx
  obtain ⟨t, ht⟩ := hu.exists_left_inv
  have := Ideal.mul_mem_left _ t (Φ.mul 0 (by omega) x hx)
  rwa [← mul_assoc, ht, one_mul] at this
end ChangeOfWeight.FreeInvariantsDescent
end
section

noncomputable section
namespace ChangeOfWeight.FreeInvariantsDescent
open NormFunctor NormFunctor.FreeQuotientModules NormFunctor.AugmentationMap IsLocalRing AddMonoidAlgebra

theorem annMem {R C : Type} [CommRing R] [AddCommGroup C] [Module R C] (I : Ideal R) (m : C) :
    letI := Module.quotientAnnihilator (R := R) (M := C)
    m ∈ (I.map (Ideal.Quotient.mk (Module.annihilator R C)) • ⊤ :
      Submodule (R ⧸ Module.annihilator R C) C) ↔ m ∈ (I • ⊤ : Submodule R C) := by
  letI := Module.quotientAnnihilator (R := R) (M := C)
  constructor
  · intro h
    exact NormFunctor.PatchingPushPull.mapInd (Ideal.Quotient.mk _) I (p := fun m => m ∈ (I • ⊤ : Submodule R C)) h
      (fun r hr x => show r • x ∈ (I • ⊤ : Submodule R C) from Submodule.smul_mem_smul hr trivial)
      (zero_mem _) (fun _ _ => add_mem)
  · intro h
    refine Submodule.smul_induction_on h (fun r hr x _ => ?_) (fun _ _ => add_mem)
    exact (Submodule.smul_mem_smul (Ideal.mem_map_of_mem (Ideal.Quotient.mk (Module.annihilator R C)) hr)
      (Submodule.mem_top (x := x)) : _)

theorem twistFree {A R ι C : Type} [CommRing A] [IsLocalRing A] [CommRing R] [Fintype ι] [DecidableEq ι]
    [AddCommGroup C] [Module R C] (a : A →+* R) (𝔟 𝔫 : Ideal A) [Finite (A ⧸ 𝔟)] (h𝔟 : 𝔟 ≤ maximalIdeal A)
    (h𝔫 : 𝔫 ≤ maximalIdeal A) (l n : ℕ) (hl : l.Prime) (δ : ι → Rˣ) (P : ι → R) (hP : ∀ i, P i ∈ 𝔫.map a)
    (hδ : ∀ i, (δ i : R) ^ l ^ n = 1) (hPow : ∀ i (m : C), (1 + P i) ^ l ^ n • m = m) (κ' : Type)
    (u : C ≃+ (κ' →₀ AddMonoidAlgebra (A ⧸ 𝔟) (ι → ZMod (l ^ n))))
    (hua : ∀ x v, u (a x • v) = (single (0 : ι → ZMod (l ^ n)) (Ideal.Quotient.mk 𝔟 x) :
      AddMonoidAlgebra (A ⧸ 𝔟) (ι → ZMod (l ^ n))) • u v)
    (huδ : ∀ i v, u ((δ i : R) • v) = (single (Pi.single i (1 : ZMod (l ^ n))) (1 : A ⧸ 𝔟) :
      AddMonoidAlgebra (A ⧸ 𝔟) (ι → ZMod (l ^ n))) • u v) :
    ∃ (κ : Type) (π : C →+ (κ →₀ A ⧸ 𝔟)), Function.Surjective π ∧
      (∀ x m, π (a x • m) = Ideal.Quotient.mk 𝔟 x • π m) ∧
      ∀ m, π m = 0 ↔ m ∈ (diamondEliminationIdeal δ P • ⊤ : Submodule R C) := by
  classical
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hMpos : 0 < l ^ n := pow_pos hl.pos n
  letI := Module.quotientAnnihilator (R := R) (M := C)
  let J := Module.annihilator R C
  let q : R →+* R ⧸ J := Ideal.Quotient.mk J
  have hq : ∀ r (m : C), q r • m = r • m := fun _ _ => rfl
  have hJ : ∀ r, q r = 0 ↔ ∀ m : C, r • m = 0 := fun r => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator]
  have hb : ∀ x ∈ 𝔟, (q.comp a) x = 0 := by
    intro x hx
    rw [RingHom.comp_apply, hJ]; intro m
    apply u.injective
    rw [hua, (Ideal.Quotient.eq_zero_iff_mem).2 hx, single_zero, zero_smul, map_zero]
  let ab : A ⧸ 𝔟 →+* R ⧸ J := Ideal.Quotient.lift 𝔟 (q.comp a) hb
  have hab : ∀ x, ab (Ideal.Quotient.mk 𝔟 x) = q (a x) := fun x => Ideal.Quotient.lift_mk _ _ _
  let δb : ι → R ⧸ J := fun i => q (δ i)
  have hδb : ∀ i, δb i ^ l ^ n = 1 := fun i => by
    show q (δ i) ^ l ^ n = 1
    rw [← map_pow, hδ, map_one]
  let s : AddMonoidAlgebra (A ⧸ 𝔟) (ι → ZMod (l ^ n)) →+* R ⧸ J := groupAlgebraCharacterRingHom ab δb hδb
  let alg : A ⧸ 𝔟 →+* AddMonoidAlgebra (A ⧸ 𝔟) (ι → ZMod (l ^ n)) := algebraMap _ _
  let Q : AddMonoidAlgebra (A ⧸ 𝔟) (ι → ZMod (l ^ n)) → Prop := fun b => ∀ v, u (s b • v) = b • u v
  have hmul : ∀ b b', Q b → Q b' → Q (b * b') := by
    intro b b' h h' v; rw [map_mul, mul_smul, h, h', mul_smul]
  have hadd : ∀ b b', Q b → Q b' → Q (b + b') := by
    intro b b' h h' v; rw [map_add, add_smul, map_add, h, h', add_smul]
  have hone : Q 1 := fun v => by rw [map_one, one_smul, one_smul]
  have hpow : ∀ b, Q b → ∀ k : ℕ, Q (b ^ k) := by
    intro b h k
    induction k with
    | zero => rw [pow_zero]; exact hone
    | succ k ih => rw [pow_succ]; exact hmul _ _ ih h
  have hgen : ∀ i, Q (single (Pi.single i 1) 1) := by
    intro i v; rw [groupAlgebraCharacterRingHom_gen]; exact huδ i v
  have halg : ∀ x, Q (alg x) := by
    intro x v
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [groupAlgebraCharacterRingHom_alg, hab, hq, hua]; rfl
  have hu : ∀ b v, u (s b • v) = b • u v := by
    intro b
    refine AddMonoidAlgebra.induction_on b ?_ (fun f g hf hg => hadd f g hf hg) (fun r f hf => ?_)
    · intro g
      show Q (single g 1)
      rw [eq_prod]
      exact Finset.prod_induction _ Q hmul hone fun i _ => hpow _ (hgen i) _
    · rw [Algebra.smul_def]; exact hmul _ _ (halg r) hf
  let Pb : ι → R ⧸ J := fun i => q (P i)
  have hPb : ∀ i, (1 + Pb i) ^ l ^ n = 1 := by
    intro i
    rw [← sub_eq_zero]
    show (1 + q (P i)) ^ l ^ n - 1 = 0
    rw [← map_one q, ← map_add, ← map_pow, ← map_sub, hJ]
    intro m; rw [sub_smul, hPow, one_smul, sub_self]
  let vb : ι → R ⧸ J := fun i => (1 + Pb i) ^ (l ^ n - 1)
  have hv : ∀ i, (1 + Pb i) * vb i = 1 := by
    intro i
    show (1 + Pb i) * (1 + Pb i) ^ (l ^ n - 1) = 1
    rw [← pow_succ', Nat.sub_add_cancel hMpos, hPb]
  have hvM : ∀ i, vb i ^ l ^ n = 1 := by
    intro i
    show ((1 + Pb i) ^ (l ^ n - 1)) ^ l ^ n = 1
    rw [← pow_mul, mul_comm, pow_mul, hPb, one_pow]
  let w : ι → R ⧸ J := fun i => δb i * vb i
  have hw : ∀ i, w i ^ l ^ n = 1 := fun i => by
    show (δb i * vb i) ^ l ^ n = 1
    rw [mul_pow, hδb, hvM, one_mul]
  let s' : AddMonoidAlgebra (A ⧸ 𝔟) (ι → ZMod (l ^ n)) →+* R ⧸ J := groupAlgebraCharacterRingHom ab w hw
  have hs'g : ∀ i, s' (single (Pi.single i 1) 1) = w i := groupAlgebraCharacterRingHom_gen ab w hw
  have hsalg : s.comp alg = ab := RingHom.ext (groupAlgebraCharacterRingHom_alg ab δb hδb)
  have h𝔟t : 𝔟 ≠ ⊤ := fun h => (maximalIdeal.isMaximal A).ne_top (eq_top_iff.2 (h ▸ h𝔟))
  haveI : Nontrivial (A ⧸ 𝔟) := Ideal.Quotient.nontrivial_iff.2 h𝔟t
  haveI : IsLocalRing (A ⧸ 𝔟) := IsLocalRing.of_surjective' (Ideal.Quotient.mk 𝔟) Ideal.Quotient.mk_surjective
  obtain ⟨r, hr⟩ : ∃ r, maximalIdeal (A ⧸ 𝔟) ^ r = ⊥ := by
    have h := IsArtinianRing.isNilpotent_jacobson_bot (R := A ⧸ 𝔟)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at h
  have hn𝔪 : 𝔫.map (Ideal.Quotient.mk 𝔟) ≤ maximalIdeal (A ⧸ 𝔟) := by
    refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨t, ht⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (t⁻¹ : (A ⧸ 𝔟)ˣ).1
    have e : Ideal.Quotient.mk 𝔟 (x * y - 1) = 0 := by
      rw [map_sub, map_mul, hy, ← ht, Units.mul_inv, map_one, sub_self]
    have h1 := h𝔟 (Ideal.Quotient.eq_zero_iff_mem.1 e)
    have h2 : x * y ∈ maximalIdeal A := Ideal.mul_mem_right _ _ (h𝔫 hx)
    have h3 := sub_mem h2 h1
    rw [sub_sub_cancel] at h3
    exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h3)
  have hPm : ∀ i, Pb i ∈ (maximalIdeal (A ⧸ 𝔟)).map ab := by
    intro i
    have h1 := Ideal.mem_map_of_mem q (hP i)
    rw [Ideal.map_map] at h1
    have e : q.comp a = ab.comp (Ideal.Quotient.mk 𝔟) := RingHom.ext fun x => (hab x).symm
    rw [e, ← Ideal.map_map] at h1
    exact Ideal.map_mono hn𝔪 h1
  have h1 : ∀ x, s' x - s x ∈ (maximalIdeal (A ⧸ 𝔟)).map (s.comp alg) := by
    rw [hsalg]
    refine congr_mod s' s _ (fun x => ?_) (fun i => ?_)
    · have : s' (alg x) - s (alg x) = 0 := by
        rw [groupAlgebraCharacterRingHom_alg, groupAlgebraCharacterRingHom_alg, sub_self]
      exact this ▸ Ideal.zero_mem _
    · rw [hs'g, groupAlgebraCharacterRingHom_gen]
      have : w i - δb i = -(δb i * vb i) * Pb i := by
        show δb i * vb i - δb i = _
        linear_combination δb i * hv i
      rw [this]
      exact Ideal.mul_mem_left _ _ (hPm i)
  obtain ⟨u', hu'⟩ := fr_congr s s' (maximalIdeal (A ⧸ 𝔟)) r hr
    (fun x => (groupAlgebraCharacterRingHom_alg ab δb hδb x).trans (groupAlgebraCharacterRingHom_alg ab w hw x).symm) h1 u hu
  let 𝔷 : Ideal (R ⧸ J) := (diamondEliminationIdeal δ P).map q
  have hz : 𝔷 = (RingHom.ker (augMap : AddMonoidAlgebra (A ⧸ 𝔟) (ι → ZMod (l ^ n)) →+* A ⧸ 𝔟)).map s' := by
    apply le_antisymm
    · refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
      rintro _ ⟨i, rfl⟩
      have h3 : q ((δ i : R) - 1 - P i) = (1 + Pb i) * s' (single (Pi.single i 1) 1 - 1) := by
        rw [map_sub, map_sub, map_sub, hs'g, map_one, map_one]
        show q (δ i : R) - 1 - q (P i) = (1 + Pb i) * (δb i * vb i - 1)
        linear_combination (-(δb i)) * hv i
      show (δ i : R) - 1 - P i ∈ Ideal.comap q _
      rw [Ideal.mem_comap, h3]
      refine Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 ?_))
      rw [map_sub, augMap_single, map_one, sub_self]
    · refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
      have h2 : ∀ x, s' x - (ab.comp augMap) x ∈ 𝔷 := by
        refine congr_mod s' (ab.comp augMap) _ (fun x => ?_) (fun i => ?_)
        · have : s' (alg x) - (ab.comp augMap) (alg x) = 0 := by
            rw [groupAlgebraCharacterRingHom_alg, RingHom.comp_apply, augMap_alg, sub_self]
          exact this ▸ Ideal.zero_mem _
        · rw [hs'g, RingHom.comp_apply, augMap_single, map_one]
          have : w i - 1 = vb i * q ((δ i : R) - 1 - P i) := by
            show δb i * vb i - 1 = _
            rw [map_sub, map_sub, map_one]
            linear_combination hv i
          rw [this]
          exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩))
      have h3 := h2 x
      rw [RingHom.comp_apply, RingHom.mem_ker.1 hx, map_zero, sub_zero] at h3
      exact h3
  obtain ⟨e, he⟩ := free_quot s' augMap alg ab 𝔷 augMap_alg (groupAlgebraCharacterRingHom_alg ab w hw) hz u' hu'
  refine ⟨κ', e.toAddMonoidHom.comp (Submodule.mkQ (𝔷 • ⊤ : Submodule (R ⧸ J) C)).toAddMonoidHom,
    e.surjective.comp (Submodule.mkQ_surjective _), fun x m => ?_, fun m => ?_⟩
  · show e (Submodule.Quotient.mk (a x • m)) = _
    have : a x • m = ab (Ideal.Quotient.mk 𝔟 x) • m := by rw [hab, hq]
    rw [this, Submodule.Quotient.mk_smul, he]
    rfl
  · show e (Submodule.Quotient.mk m) = 0 ↔ _
    rw [AddEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    exact annMem (diamondEliminationIdeal δ P) m
end ChangeOfWeight.FreeInvariantsDescent
end
end
section

noncomputable section
namespace ChangeOfWeight.FreeInvariantsDescent
open NormFunctor

section
variable {A R 𝕋 ι W K Δ Tp Gp : Type} [CommRing A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W]
  [MulAction W ι] [MulSemiringAction W R] [Monoid K] [Monoid Δ] [One Tp] [Group Gp] [DecidableEq ι] {κ : K →* Δ}
  {a : A →+* 𝕋} {α : 𝕋 →+* R} {M : ℕ} {δ : ι → Rˣ} (L : FunctorialTaylorWilesLevel A R 𝕋 ι W K Δ Tp Gp κ a α M δ)

theorem nrmApply (X : FiniteCoefficientModule A K) (j : ℕ) (x : (L.C₁ X).X j) : L.nrm X j x = ∑ w, L.s w X j x := by
  simp [FunctorialTaylorWilesLevel.nrm]

theorem nrmNat {X Y : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (j : ℕ) (x : (L.C₁ X).X j) :
    (L.map₁ f).f j (L.nrm X j x) = L.nrm Y j ((L.map₁ f).f j x) := by
  rw [nrmApply, nrmApply, map_sum]
  exact Finset.sum_congr rfl fun w _ => (L.s_nat w f j x).symm

theorem mapEq {X Y : FiniteCoefficientModule A K} (f g : FiniteCoefficientModule.Hom X Y) (h : f.1 = g.1) (j : ℕ) (v : (L.C₁ X).X j) :
    (L.map₁ f).f j v = (L.map₁ g).f j v := by
  rw [Subtype.ext h]

include L in
theorem stab (P : ι → R) (hP : ∀ (w : W) i, w • P i = P (w • i)) (w : W) (r : R) (hr : r ∈ diamondEliminationIdeal δ P) :
    w • r ∈ diamondEliminationIdeal δ P := by
  have : diamondEliminationIdeal δ P ≤ (diamondEliminationIdeal δ P).comap (MulSemiringAction.toRingHom W R w) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    exact Ideal.subset_span ⟨w • l, by simp [smul_sub, L.perm, hP]⟩
  exact this hr

section
variable {I : Ideal R} (hN : ratioNormIdeal M δ ≤ I)
include hN
theorem sPres (hI : ∀ (w : W), ∀ r ∈ I, w • r ∈ I) (w : W) (X : FiniteCoefficientModule A K) (j : ℕ) {m : (L.C₁ X).X j}
    (hm : m ∈ (I • ⊤ : Submodule R ((L.C₁ X).X j))) : L.s w X j m ∈ (I • ⊤ : Submodule R ((L.C₁ X).X j)) := by
  refine Submodule.smul_induction_on (p := fun m => L.s w X j m ∈ (I • ⊤ : Submodule R ((L.C₁ X).X j))) hm ?_ ?_
  · intro r hr x _
    have := add_mem (Submodule.smul_mono hN le_rfl (L.s_smul w X j r x))
      (Submodule.smul_mem_smul (hI w r hr) (Submodule.mem_top (x := L.s w X j x)))
    simpa using this
  · intro x y hx hy
    rw [map_add]; exact add_mem hx hy

theorem nrmSmul (X : FiniteCoefficientModule A K) (j : ℕ) (r : R) (hr : ∀ w : W, w • r = r) (x : (L.C₁ X).X j) :
    L.nrm X j (r • x) - r • L.nrm X j x ∈ (I • ⊤ : Submodule R ((L.C₁ X).X j)) := by
  rw [nrmApply, nrmApply, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun w _ => Submodule.smul_mono hN le_rfl ?_
  simpa [hr] using L.s_smul w X j r x

theorem sNrm (X : FiniteCoefficientModule A K) (j : ℕ) (w : W) (x : (L.C₁ X).X j) :
    L.s w X j (L.nrm X j x) - L.nrm X j x ∈ (I • ⊤ : Submodule R ((L.C₁ X).X j)) := by
  have e : L.nrm X j x = ∑ w', L.s (w * w') X j x := by
    rw [nrmApply]
    exact (Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun _ => rfl).symm
  nth_rewrite 2 [e]
  rw [nrmApply, map_sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun w' _ => Submodule.smul_mono hN le_rfl (L.s_mul w w' X j x)
end

theorem mulLift (X : FiniteCoefficientModule A K) (𝔫 : Ideal A) (N : Submodule A X.X) (hN : ∀ d, ∀ u ∈ N, X.act d u ∈ N)
    (hN' : N = 𝔫 • ⊤) (η : A) (hη : η ∈ 𝔫) (j : ℕ) (m : (L.C₁ X).X j) :
    ∃ y : (L.C₁ (X.sub N hN)).X j, (L.map₁ (X.incl N hN)).f j y = α (a η) • m := by
  have hmem : ∀ v : X.X, η • v ∈ N := fun v => hN' ▸ Submodule.smul_mem_smul hη trivial
  let f : FiniteCoefficientModule.Hom X (X.sub N hN) := ⟨LinearMap.codRestrict N (η • LinearMap.id) hmem, fun d v => by
    apply Subtype.ext
    show η • X.act d v = X.act d (η • v)
    rw [map_smul]⟩
  refine ⟨(L.map₁ f).f j m, ?_⟩
  rw [← L.comp₁ f (X.incl N hN)]
  exact (mapEq L _ (FiniteCoefficientModule.smulHom₂ X η) (LinearMap.ext fun v => rfl) j m).trans (L.smul₁ X η j m)
end
end ChangeOfWeight.FreeInvariantsDescent
end
end
section

noncomputable section
namespace ChangeOfWeight.FreeInvariantsDescent
open NormFunctor

section
variable {A R 𝕋 ι W K Δ Tp Gp : Type} [CommRing A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W]
  [MulAction W ι] [MulSemiringAction W R] [Monoid K] [Monoid Δ] [One Tp] [Group Gp] [DecidableEq ι] {κ : K →* Δ}
  {a : A →+* 𝕋} {α : 𝕋 →+* R} {M : ℕ} {δ : ι → Rˣ} (L : FunctorialTaylorWilesLevel A R 𝕋 ι W K Δ Tp Gp κ a α M δ)

def piCoefficientModule (X : FiniteCoefficientModule A K) (T : Type) [Finite T] : FiniteCoefficientModule A K where
  X := T → X.X
  fin := by haveI := X.fin; infer_instance
  act :=
    { toFun := fun d => LinearMap.pi fun t => (X.act d).comp (LinearMap.proj t)
      map_one' := LinearMap.ext fun f => funext fun t => by simp
      map_mul' := fun d d' => LinearMap.ext fun f => funext fun t => by simp [Module.End.mul_apply] }

theorem piCoefficientModule_act (X : FiniteCoefficientModule A K) (T : Type) [Finite T] (d : K) (f : T → X.X) (t : T) :
    (piCoefficientModule X T).act d f t = X.act d (f t) := rfl

def piCoefficientProj (X : FiniteCoefficientModule A K) (T : Type) [Finite T] (t : T) : FiniteCoefficientModule.Hom (piCoefficientModule X T) X :=
  ⟨LinearMap.proj t, fun _ _ => rfl⟩

theorem scalMem (X Y : FiniteCoefficientModule A K) (𝔫 : Ideal A) (x : A) (hx : x ∈ 𝔫) (φ ψ : FiniteCoefficientModule.Hom Y X)
    (h : ∀ v, ψ.1 v = x • φ.1 v) (j : ℕ) (z : (L.C₁ Y).X j) :
    (L.map₁ ψ).f j z ∈ (𝔫.map (α.comp a) • ⊤ : Submodule R ((L.C₁ X).X j)) := by
  have e : (L.map₁ ψ).f j z = α (a x) • (L.map₁ φ).f j z :=
    (mapEq L ψ ⟨(FiniteCoefficientModule.smulHom₂ X x).1.comp φ.1, fun d v => by
        show (FiniteCoefficientModule.smulHom₂ X x).1 (φ.1 (Y.act d v)) = X.act d ((FiniteCoefficientModule.smulHom₂ X x).1 (φ.1 v))
        rw [φ.2]; exact (FiniteCoefficientModule.smulHom₂ X x).2 d _⟩
      (LinearMap.ext fun v => h v) j z).trans
      ((L.comp₁ φ (FiniteCoefficientModule.smulHom₂ X x) j z).trans (L.smul₁ X x j _))
  rw [e]
  exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem (α.comp a) hx) trivial

theorem startMem (X : FiniteCoefficientModule A K) (𝔟 𝔫 : Ideal A) [Finite (A ⧸ 𝔟)] (hb : ∀ x ∈ 𝔟, ∀ v : X.X, x • v = 0)
    (htr : L.tr ≤ 𝔟) (N : Submodule A X.X) (hN : ∀ d, ∀ u ∈ N, X.act d u ∈ N) (hN' : N = 𝔫 • ⊤) (j : ℕ)
    (x : (L.C₁ (X.sub N hN)).X j) :
    (L.map₁ (X.incl N hN)).f j x ∈ (𝔫.map (α.comp a) • ⊤ : Submodule R ((L.C₁ X).X j)) := by
  classical
  let T := 𝔫.map (Ideal.Quotient.mk 𝔟)
  haveI : Fintype T := Fintype.ofFinite T
  have hσ : ∀ t : T, ∃ η ∈ 𝔫, Ideal.Quotient.mk 𝔟 η = t := fun t =>
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 t.2
  choose σ hσ𝔫 hσe using hσ
  let Xt := piCoefficientModule X T
  let glS : Finset T → (T → X.X) →ₗ[A] X.X := fun s =>
    { toFun := fun f => ∑ t ∈ s, σ t • f t
      map_add' := fun f f' => by simp [Finset.sum_add_distrib, smul_add]
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun t _ => smul_comm _ _ _ }
  have hglS : ∀ s : Finset T, ∀ d (f : T → X.X), glS s (fun t => X.act d (f t)) = X.act d (glS s f) := by
    intro s d f
    show ∑ t ∈ s, σ t • X.act d (f t) = X.act d (∑ t ∈ s, σ t • f t)
    rw [map_sum]; simp only [map_smul]
  have hgm : ∀ f : T → X.X, glS Finset.univ f ∈ N := fun f =>
    Submodule.sum_mem _ fun t _ => hN' ▸ Submodule.smul_mem_smul (hσ𝔫 t) trivial
  let g : FiniteCoefficientModule.Hom Xt (X.sub N hN) := ⟨LinearMap.codRestrict N (glS Finset.univ) hgm, fun d f =>
    Subtype.ext (hglS Finset.univ d f)⟩
  have hsurj : Function.Surjective g.1 := by
    have h : ∀ n ∈ (𝔫 • ⊤ : Submodule A X.X), ∃ f, glS Finset.univ f = n := by
      intro n hn
      refine Submodule.smul_induction_on hn (fun η hη v _ => ?_) ?_
      · let t : T := ⟨Ideal.Quotient.mk 𝔟 η, Ideal.mem_map_of_mem _ hη⟩
        refine ⟨Pi.single t v, ?_⟩
        show ∑ t', σ t' • (Pi.single t v : T → X.X) t' = η • v
        rw [Finset.sum_eq_single t (fun t' _ h => by simp [Pi.single_eq_of_ne h]) (by simp),
          Pi.single_eq_same]
        have e : σ t - η ∈ 𝔟 := by
          rw [← Ideal.Quotient.eq, hσe]
        rw [← sub_eq_zero, ← sub_smul]
        exact hb _ e v
      · rintro _ _ ⟨f, rfl⟩ ⟨f', rfl⟩
        exact ⟨f + f', map_add _ _ _⟩
    rintro ⟨n, hn⟩
    obtain ⟨f, hf⟩ := h n (hN' ▸ hn)
    exact ⟨f, Subtype.ext hf⟩
  have hker : ∀ d, ∀ f ∈ LinearMap.ker g.1, Xt.act d f ∈ LinearMap.ker g.1 := by
    intro d f hf
    rw [LinearMap.mem_ker] at hf ⊢
    rw [g.2 d f, hf, map_zero]
  have ses : FiniteCoefficientModule.IsShortExact₂ (Xt.incl (LinearMap.ker g.1) hker) g :=
    ⟨Subtype.val_injective, hsurj, Submodule.range_subtype _⟩
  obtain ⟨-, hs, -⟩ := L.exact₁ _ g ses (fun y hy f => funext fun t => hb y (htr hy) (f t)) j
  obtain ⟨z, rfl⟩ := hs x
  rw [← L.comp₁ g (X.incl N hN)]
  have sumG : ∀ s : Finset T, ∀ ψ : FiniteCoefficientModule.Hom Xt X, (∀ f : T → X.X, ψ.1 f = glS s f) →
      (L.map₁ ψ).f j z ∈ (𝔫.map (α.comp a) • ⊤ : Submodule R ((L.C₁ X).X j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro ψ h
      exact scalMem L X Xt 𝔫 0 (zero_mem _) (piCoefficientProj X T ⟨0, zero_mem _⟩) ψ
        (fun v => by rw [h v, zero_smul]; rfl) j z
    | insert t s ht ih =>
      intro ψ h
      let ψ1 : FiniteCoefficientModule.Hom Xt X := ⟨σ t • (LinearMap.proj t : (T → X.X) →ₗ[A] X.X), fun d f => by
        show σ t • X.act d (f t) = X.act d (σ t • f t)
        rw [map_smul]⟩
      let ψ2 : FiniteCoefficientModule.Hom Xt X := ⟨glS s, fun d f => hglS s d f⟩
      rw [(mapEq L ψ _ (LinearMap.ext fun f => by
        rw [h f]
        show ∑ t' ∈ insert t s, σ t' • f t' = σ t • f t + ∑ t' ∈ s, σ t' • f t'
        rw [Finset.sum_insert ht]) j z).trans (L.add₁ ψ1 ψ2 j z)]
      exact add_mem (scalMem L X Xt 𝔫 (σ t) (hσ𝔫 t) (piCoefficientProj X T t) ψ1 (fun v => rfl) j z) (ih ψ2 fun f => rfl)
  exact sumG Finset.univ _ fun f => rfl
end
end ChangeOfWeight.FreeInvariantsDescent
end
end
section

noncomputable section
namespace ChangeOfWeight
open NormFunctor NormFunctor.PatchingPushPull IsLocalRing

theorem FreeInvariantsDescent.mapNeTop {A : Type} [CommRing A] [IsLocalRing A] {𝔟 𝔫 : Ideal A} (h𝔟 : 𝔟 ≤ maximalIdeal A)
    (h𝔫 : 𝔫 ≤ maximalIdeal A) : 𝔫.map (Ideal.Quotient.mk 𝔟) ≠ ⊤ := by
  intro h
  have h1 : (1 : A ⧸ 𝔟) ∈ 𝔫.map (Ideal.Quotient.mk 𝔟) := h ▸ Submodule.mem_top
  obtain ⟨x, hx, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h1
  rw [← map_one (Ideal.Quotient.mk 𝔟), Ideal.Quotient.eq] at e
  have := sub_mem (h𝔫 hx) (h𝔟 e)
  rw [sub_sub_cancel] at this
  exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem invFHolds : ChangeOfWeight.T.FreeCoefficientInvariantsAreNorms := by
  intro A R 𝕋 ι W K Δ Tp Gp _ _ _ _ _ _ _ _ _ _ _ _ _ _ κ a α l n δ L P 𝔫 𝔟 ϖ v r b c hl hfin h𝔟 htr ⟨Φ⟩ hc h𝔫
    hP hPW hN hδ X hX hPow N hNs hN' j x hinv
  classical
  haveI := hfin
  obtain ⟨⟨ι', e⟩⟩ := hX
  have hbX : ∀ y ∈ 𝔟, ∀ u : X.X, y • u = 0 := by
    intro y hy u
    apply e.injective
    rw [map_smul, map_zero]
    ext k
    rw [Finsupp.smul_apply, Finsupp.zero_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      (Ideal.Quotient.eq_zero_iff_mem).2 hy, zero_mul]
  obtain ⟨κ', u, hua, huδ⟩ := L.freeD 𝔟 hfin htr X ⟨⟨ι', e⟩⟩ j
  obtain ⟨κ0, π, hs, hl, h0⟩ := FreeInvariantsDescent.twistFree (C := (L.C₁ X).X j) (α.comp a) 𝔟 𝔫 h𝔟 h𝔫 l n hl δ P hP hδ
    (fun i m => hPow i j m) κ' u (fun y w => hua y w) huδ
  have hcoord : ∀ (I : Ideal A) m, π m ∈ (I.map (Ideal.Quotient.mk 𝔟) • ⊤ : Submodule (A ⧸ 𝔟) (κ0 →₀ A ⧸ 𝔟)) ↔
      m ∈ ((diamondEliminationIdeal δ P ⊔ I.map (α.comp a)) • ⊤ : Submodule R ((L.C₁ X).X j)) := by
    intro I m
    constructor
    · intro h
      obtain ⟨m', hm', e'⟩ := pull (α.comp a) (Ideal.Quotient.mk 𝔟) I π hs hl h
      have h1 : m - m' ∈ (diamondEliminationIdeal δ P • ⊤ : Submodule R ((L.C₁ X).X j)) := (h0 _).1 (by rw [map_sub, e', sub_self])
      have := add_mem (Submodule.smul_mono le_sup_left le_rfl h1)
        (Submodule.smul_mono (le_sup_right (a := diamondEliminationIdeal δ P)) le_rfl hm')
      simpa using this
    · intro h
      rw [Submodule.sup_smul] at h
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 h
      rw [map_add, (h0 p).2 hp, zero_add]
      exact push (α.comp a) (Ideal.Quotient.mk 𝔟) I π hl hq
  have hmc : ∀ I : Ideal (A ⧸ 𝔟), (I.comap (Ideal.Quotient.mk 𝔟)).map (Ideal.Quotient.mk 𝔟) = I :=
    fun I => Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective I
  have stE : ∀ w : W, ∀ r ∈ diamondEliminationIdeal δ P, w • r ∈ diamondEliminationIdeal δ P := FreeInvariantsDescent.stab L P hPW
  choose G₀ hG₀ using fun w : W => descend π hs (π.comp (L.s w X j)) fun m hm =>
    (h0 _).2 (FreeInvariantsDescent.sPres L hN stE w X j ((h0 _).1 hm))
  have eq : ∀ m m', m - m' ∈ (diamondEliminationIdeal δ P • ⊤ : Submodule R ((L.C₁ X).X j)) → π m = π m' := by
    intro m m' h; rw [← sub_eq_zero, ← map_sub]; exact (h0 _).2 h
  let G : W → (κ0 →₀ A ⧸ 𝔟) →ₗ[A ⧸ 𝔟] (κ0 →₀ A ⧸ 𝔟) := fun w =>
    { toFun := G₀ w, map_add' := by simp
      map_smul' := fun t z => by
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
        obtain ⟨m, rfl⟩ := hs z
        rw [← hl, hG₀, hG₀, RingHom.id_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← hl]
        refine eq _ _ (Submodule.smul_mono hN le_rfl ?_)
        simpa [L.fix] using L.s_smul w X j ((α.comp a) t) m }
  have hG : ∀ w m, G w (π m) = π (L.s w X j m) := fun w m => hG₀ w m
  have hGN : ∀ w m, G w (π (L.nrm X j m)) = π (L.nrm X j m) := fun w m =>
    (hG _ _).trans (eq _ _ (FreeInvariantsDescent.sNrm L hN X j w m))
  let D : Submodule (A ⧸ 𝔟) (κ0 →₀ A ⧸ 𝔟) :=
    { carrier := Set.range fun m => π (L.nrm X j m)
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩; exact ⟨m + m', by simp⟩
      smul_mem' := by
        rintro t _ ⟨m, rfl⟩
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
        refine ⟨(α.comp a) t • m, ?_⟩
        show π (L.nrm X j ((α.comp a) t • m)) = Ideal.Quotient.mk 𝔟 t • π (L.nrm X j m)
        rw [← hl]
        exact eq _ _ (FreeInvariantsDescent.nrmSmul L hN X j _ (fun w => L.fix w (a t)) m) }
  haveI : Nontrivial (A ⧸ 𝔟) := Ideal.Quotient.nontrivial_iff.2 fun h =>
    (maximalIdeal.isMaximal A).ne_top (eq_top_iff.2 (h ▸ h𝔟))
  haveI : IsLocalRing (A ⧸ 𝔟) := IsLocalRing.of_surjective' (Ideal.Quotient.mk 𝔟) Ideal.Quotient.mk_surjective
  obtain ⟨hr1, hF1, hF1'⟩ := FreeInvariantsDescent.filtOne Φ (FreeInvariantsDescent.mapNeTop h𝔟 h𝔫)
  have hy : ∀ w, G w (π ((L.map₁ (X.incl N hNs)).f j x)) = π ((L.map₁ (X.incl N hNs)).f j x) := fun w =>
    (hG w _).trans (eq _ _ (hinv w))
  have hy1 : π ((L.map₁ (X.incl N hNs)).f j x) ∈ (Φ.F 1 • ⊤ : Submodule (A ⧸ 𝔟) (κ0 →₀ A ⧸ 𝔟)) := by
    have h1 := FreeInvariantsDescent.startMem L X 𝔟 𝔫 hbX htr N hNs hN' j x
    have h2 := (hcoord 𝔫 _).2 (Submodule.smul_mono (le_sup_right (a := diamondEliminationIdeal δ P)) le_rfl h1)
    exact Submodule.smul_mono hF1' le_rfl h2
  have inv' : ∀ 𝔠 𝔠' : Ideal (A ⧸ 𝔟), 𝔫.map (Ideal.Quotient.mk 𝔟) ≤ 𝔠 → 𝔫.map (Ideal.Quotient.mk 𝔟) ≤ 𝔠' →
      (∀ y, 2 * y ∈ 𝔠 → y ∈ 𝔠') → ∀ z, (∀ w, G w z - z ∈ (𝔠 • ⊤ : Submodule (A ⧸ 𝔟) (κ0 →₀ A ⧸ 𝔟))) →
      ∃ d ∈ D, z - d ∈ (𝔠' • ⊤ : Submodule (A ⧸ 𝔟) (κ0 →₀ A ⧸ 𝔟)) := by
    intro 𝔠 𝔠' h h' h2 z hz
    obtain ⟨m, rfl⟩ := hs z
    have hn0 : 𝔫 ≤ 𝔠.comap (Ideal.Quotient.mk 𝔟) := fun y hy => h (Ideal.mem_map_of_mem _ hy)
    have hn0' : 𝔫 ≤ 𝔠'.comap (Ideal.Quotient.mk 𝔟) := fun y hy => h' (Ideal.mem_map_of_mem _ hy)
    have h20 : ∀ y, 2 * y ∈ 𝔠.comap (Ideal.Quotient.mk 𝔟) → y ∈ 𝔠'.comap (Ideal.Quotient.mk 𝔟) := by
      intro y hy
      rw [Ideal.mem_comap] at hy ⊢
      rw [map_mul, map_ofNat] at hy
      exact h2 _ hy
    obtain ⟨y, hy⟩ := L.inv 𝔟 hfin htr X ⟨⟨ι', e⟩⟩ j _ _
      (fun y hy => Ideal.mem_comap.2 (by rw [Ideal.Quotient.eq_zero_iff_mem.2 hy]; exact zero_mem _)) h20 m fun w => by
      rw [← NormFunctor.NormQuotientLift.supEq hP hn0, ← hcoord, hmc, map_sub, ← hG]
      exact hz w
    obtain ⟨m', rfl⟩ := L.projSurjective X j y
    refine ⟨π (L.nrm X j m'), ⟨m', rfl⟩, ?_⟩
    rw [L.inclusionProj, ← FreeInvariantsDescent.nrmApply L X j m', ← Submodule.Quotient.mk_sub, NormFunctor.NormQuotientLift.quotMem,
      ← NormFunctor.NormQuotientLift.supEq hP hn0', ← hcoord, hmc, map_sub] at hy
    exact hy
  obtain ⟨d, hd, hd'⟩ := FreeInvariantsDescent.keyN Φ hc hr1 G D (fun w d hd => by obtain ⟨m, rfl⟩ := hd; exact hGN w m)
    inv' _ hy hy1
  have hlift : ∀ d ∈ 𝔫.map (Ideal.Quotient.mk 𝔟) • D, ∃ y : (L.C₁ (X.sub N hNs)).X j,
      π ((L.map₁ (X.incl N hNs)).f j (L.nrm _ j y)) = d := by
    intro d hd
    refine Submodule.smul_induction_on hd (fun t ht d hd => ?_) ?_
    · obtain ⟨η, hη, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ht
      obtain ⟨m, rfl⟩ := hd
      obtain ⟨y, hy⟩ := FreeInvariantsDescent.mulLift L X 𝔫 N hNs hN' η hη j m
      refine ⟨y, ?_⟩
      rw [FreeInvariantsDescent.nrmNat, hy]
      show π (L.nrm X j ((α.comp a) η • m)) = Ideal.Quotient.mk 𝔟 η • π (L.nrm X j m)
      rw [← hl]
      exact eq _ _ (FreeInvariantsDescent.nrmSmul L hN X j _ (fun w => L.fix w (a η)) m)
    · rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩
      exact ⟨y + y', by simp⟩
  obtain ⟨y, hyd⟩ := hlift d (Submodule.smul_mono_left hF1 hd)
  refine ⟨y, ?_⟩
  have e1 : Ideal.span {α (a ϖ) ^ c} = (Ideal.span {ϖ ^ c}).map (α.comp a) := by
    rw [Ideal.map_span, Set.image_singleton, map_pow]; rfl
  have e2 : Ideal.span {Ideal.Quotient.mk 𝔟 ϖ ^ c} = (Ideal.span {ϖ ^ c}).map (Ideal.Quotient.mk 𝔟) := by
    rw [Ideal.map_span, Set.image_singleton, map_pow]
  rw [e1, ← hcoord, map_sub, hyd]
  rwa [e2] at hd'
end ChangeOfWeight
end
end
