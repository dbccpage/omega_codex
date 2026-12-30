import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions

set_option backward.isDefEq.respectTransparency false
open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace LocalLanglandsTheory.Ind
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob)

theorem under_smul {k : Fld} {s : GQ} (hs : s ∈ Gal k) (P : Ideal (𝓞 Qb)) : (s • P).under (𝓞 k) = P.under (𝓞 k) := by
  ext a
  rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, CharactersWithLocalConditions.smul_alg (inv_mem hs)]

theorem max_smul {D : Datum} (h : WeilFacts D) (s : GQ) {P : Ideal (𝓞 Qb)} (hP : P.IsMaximal) : (s • P).IsMaximal := by
  obtain ⟨p, x, rfl⟩ := h.onto P hP
  obtain ⟨y, hy⟩ := D.onto s⁻¹
  have := (h.max p (x * y)).1
  rwa [h.move, hy, inv_inv] at this

variable {k K : Fld} [NumberField k] [NumberField K]

theorem mem_sub (hk : k ≤ K) {P : Ideal (𝓞 Qb)} (hP : P.IsMaximal) (g : GQ) : g ∈ WW K P ↔ g ∈ WW k P ∧ g ∈ Gal K := by
  have := (LocalCoefficients.wlf.weil.sub (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt K P hP) ⟨hk, rfl⟩).1
  change WW K P = WW k P ⊓ Gal K at this
  rw [this, Subgroup.mem_inf]

theorem nrm_sub (hk : k ≤ K) {P : Ideal (𝓞 Qb)} (hP : P.IsMaximal) {g : GQ} (hg : g ∈ WW K P) (s : ℂ) : nrm K P s g = nrm k P s g := by
  obtain ⟨f, -, h1, h2, -⟩ := (LocalCoefficients.wlf.weil.sub (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt K P hP) ⟨hk, rfl⟩).2
  have h3 := h2 g hg
  change GaloisComparison.qq K P = GaloisComparison.qq k P ^ f at h1
  change deg k P g = f * deg K P g at h3
  unfold nrm
  rw [h1, h3]
  push_cast
  rw [mul_assoc, Complex.natCast_cpow_natCast_mul]

theorem conj_mem {P : Ideal (𝓞 Qb)} (hP : P.IsMaximal) {t : GQ} (ht : t ∈ Gal k) (g : GQ) :
    (t⁻¹ * g * t ∈ WW k (t⁻¹ • P) ↔ g ∈ WW k P) ∧ ∀ s, nrm k (t⁻¹ • P) s (t⁻¹ * g * t) = nrm k P s g := by
  have := LocalCoefficients.wlf.weil.conj (PolarisedDeformation.pt k P hP) t⁻¹ (t⁻¹ * g * t) (inv_mem ht)
  rw [show t⁻¹⁻¹ * (t⁻¹ * g * t) * t⁻¹ = g by group] at this
  obtain ⟨h1, h2⟩ := this
  refine ⟨h1, fun s => ?_⟩
  change deg k (t⁻¹ • P) (t⁻¹ * g * t) = deg k P g at h2
  unfold nrm GaloisComparison.qq
  rw [h2, under_smul (inv_mem ht)]

theorem mackey (hk : k ≤ K) {P : Ideal (𝓞 Qb)} (hP : P.IsMaximal) {t : GQ} (hP' : (t⁻¹ • P).IsMaximal) (ht : t ∈ Gal k) (g : GQ) :
    (t⁻¹ * g * t ∈ WW K (t⁻¹ • P) ↔ g ∈ WW k P ∧ t⁻¹ * g * t ∈ Gal K) ∧
      (t⁻¹ * g * t ∈ WW K (t⁻¹ • P) → ∀ s, nrm K (t⁻¹ • P) s (t⁻¹ * g * t) = nrm k P s g) :=
  ⟨by rw [mem_sub hk hP', (conj_mem hP ht g).1], fun h s => by rw [nrm_sub hk hP' h, (conj_mem hP ht g).2]⟩

theorem loc_gal {D : Datum} (B : Base D) {p : Nat.Primes} {x : D.Z} {σ : GQ} (hσ : σ ∈ WW k (D.prime p x)) (c : SU2) :
    D.gal (D.loc p x σ c) = σ ∧ D.H (inc k) (D.loc p x σ c) := by
  have h := (((B.bridge k).2 D).2 p x (B.weil.max p x).1 _ σ _).2 ⟨rfl, hσ, rfl⟩
  have h' := B.weil.inW k (inc k) _ p x σ _ h
  exact ⟨B.weil.gal p x σ c h'.1, h'.2 c⟩

omit [NumberField k] in
theorem finite_emb : Finite (Emb k K) :=
  Subgroup.quotient_finite_of_isOpen _ ((CharactersWithLocalConditions.isOpen_Gal K).preimage (continuous_subtype_val (p := fun g => g ∈ Gal k)))

end LocalLanglandsTheory.Ind

namespace LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)

theorem s_indRep : St_indRep := by
  intro D B k K _ _ hk
  haveI : Finite (Emb k K) := Ind.finite_emb
  letI := Fintype.ofFinite (Emb k K)
  choose y hy using fun t : Emb k K => D.onto (t.out : GQ)
  refine ⟨inferInstance, y, hy, fun n ρ hρ => ?_⟩
  have bk := ((B.bridge k).2 D).1
  have bK := ((B.bridge K).2 D).1
  obtain ⟨r, hr, e⟩ := (B.reps k).ind K (inc K) (Emb k K) y n (fun g => (ρ g).trace) (B.weil.isOpen K (inc K))
    (fun g hg => (bk g).2 (CharactersWithLocalConditions.Gal_anti hk ((bK g).1 hg))) (fun t => (bk _).2 (by rw [hy]; exact t.out.2))
    (fun g hg => by
      have key : ∀ t : Emb k K, D.H (inc K) ((y t)⁻¹ * g) ↔ t = ((⟨D.gal g, (bk g).1 hg⟩ : Gal k) : Emb k K) := fun t => by
        rw [bK, map_mul, map_inv, hy]
        conv_rhs => rw [← QuotientGroup.out_eq' t, QuotientGroup.eq, Subgroup.mem_subgroupOf]
        rfl
      exact ⟨_, (key _).2 rfl, fun t ht => (key t).1 ht⟩) ⟨ρ, hρ, fun _ _ => rfl⟩
  exact ⟨_, r, hr, fun g hg => by rw [e g hg, finsum_eq_sum_of_fintype]⟩

end LocalLanglandsTheory
