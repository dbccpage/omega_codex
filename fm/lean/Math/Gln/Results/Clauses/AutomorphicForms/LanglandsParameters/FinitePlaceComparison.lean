import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.Defs
import Gln.Reciprocity.LocalLanglands.WeilGroups.FrobeniusElements

set_option autoImplicit false

open NumberField Matrix Complex RamanujanSelberg
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Param
open LocalLanglandsTheory
open GeneralLinearForms.MainStatements₂ (Langlands Isobaric Weil WeilDeligne)

theorem deg_pow_iff {P : Ideal (𝓞 Qb)} {p f : ℕ} (hf : 0 < f) {σ : GQ} {m : ℤ} : Deg P (p ^ f) σ m ↔ Deg P p σ (f * m) := by
  refine ⟨WeilAux.deg_of_pow, fun h => ?_⟩
  rw [WeilAux.deg_iff] at *
  obtain ⟨a, b, e, h⟩ := h
  obtain ⟨c, rfl⟩ : ∃ c, f = c + 1 := ⟨f - 1, by omega⟩
  have h0 : 0 ≤ m + b := by
    have h1 : ((c + 1 : ℕ) : ℤ) * (m + b) = a + c * b := by push_cast at e ⊢; linarith
    exact le_of_mul_le_mul_left (a := ((c + 1 : ℕ) : ℤ)) (by rw [h1, mul_zero]; positivity) (by positivity)
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le h0
  have h2 : (c + 1) * d = a + c * b := by
    have : ((c : ℤ) + 1) * d = a + c * b := by rw [← hd]; push_cast at e; linarith
    exact_mod_cast this
  refine ⟨d, b, by linarith, fun x => ?_⟩
  rw [← pow_mul, ← pow_mul, h2, show (c + 1) * b = b + c * b by ring, pow_add, pow_add, pow_mul _ (p ^ b), h, ← pow_mul]

theorem deg_conj_iff {P : Ideal (𝓞 Qb)} {q : ℕ} {σ : GQ} {m : ℤ} (g : GQ) :
    Deg (P.comap (MulSemiringAction.toRingHom GQ (𝓞 Qb) g)) q σ m ↔ Deg P q (g * σ * g⁻¹) m := by
  refine ⟨WeilAux.deg_conj g, fun ⟨a, b, e, h⟩ => ⟨a, b, e, fun x => ?_⟩⟩
  simpa [Ideal.mem_comap, mul_smul, smul_sub, smul_pow'] using h (g • x)

variable {L : Langlands} {D : Datum} {θ : L.Z ≃ₜ* D.Z} {K : Type} [Field K] [NumberField K] {ε : K →+* Qb}

noncomputable abbrev translatedEmbedding (L : Langlands) (x : L.Z) (ε : K →+* Qb) : K →+* Qb := (L.gal x : Qb →+* Qb).comp ε

theorem mem_sub {z : L.Z} : z ∈ L.sub ε ↔ ∀ a, L.gal z (ε a) = ε a := by
  simp only [Langlands.sub, Subgroup.mem_comap, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
  rfl

theorem mem_sub_mv (x z : L.Z) : z ∈ L.sub (translatedEmbedding L x ε) ↔ x⁻¹ * z * x ∈ L.sub ε := by
  simp only [mem_sub, map_mul, map_inv]
  refine forall_congr' fun a => ?_
  exact ((L.gal x).symm_apply_eq (x := L.gal z (L.gal x (ε a))) (y := ε a)).symm

theorem Identifies.H_iff (I : Identifies L D θ) (z : L.Z) : D.H ε (θ z) ↔ z ∈ L.sub ε := by
  rw [mem_sub, Datum.H, I.gal]

variable {p : ℕ} [hp : Fact p.Prime] {v : Pl K}

theorem Identifies.place_iff (I : Identifies L D θ) (x : L.Z) :
    (∀ a : 𝓞 K, a ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom ε a ∈ D.prime ⟨p, hp.out⟩ (θ x)) ↔ L.IsPlace (translatedEmbedding L x ε) p v := by
  refine forall_congr' fun a => iff_congr Iff.rfl ?_
  unfold Datum.prime
  rw [Ideal.mem_comap, I.prime, I.gal]
  rfl

theorem absNorm_of_place (h : L.IsPlace ε p v) : ∃ f, 0 < f ∧ Ideal.absNorm v.asIdeal = p ^ f := by
  have h1 : (p : 𝓞 K) ∈ v.asIdeal := (h _).2 (by
    have : L.padic p (ε ((p : 𝓞 K) : K)) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by simp
    rw [this, norm_algebraMap']
    exact Padic.norm_p_lt_one)
  obtain ⟨f, hf⟩ := WeilAux.absNorm_eq v hp.out h1
  refine ⟨f, Nat.pos_of_ne_zero ?_, hf⟩
  rintro rfl
  exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 (by simpa using hf))

theorem q_eq {f : ℕ} (h : Ideal.absNorm v.asIdeal = p ^ f) : q v = (p : ℝ) ^ f := by
  have : q v = (Ideal.absNorm v.asIdeal : ℝ) := rfl
  rw [this, h, Nat.cast_pow]

theorem Identifies.weil_iff (I : Identifies L D θ) (x : L.Z) {f : ℕ} (hf : 0 < f) (h : Ideal.absNorm v.asIdeal = p ^ f) (σ : GQ) (m : ℤ) :
    D.Weil ε v ⟨p, hp.out⟩ (θ x) σ m ↔ L.IsPlace (translatedEmbedding L x ε) p v ∧ ∃ w : Weil p, w.val.2.toAdd = f * m ∧
      L.fin p (w, 1) ∈ L.sub (translatedEmbedding L x ε) ∧ L.gal (L.fin p (w, 1)) = L.gal x * σ * (L.gal x)⁻¹ := by
  unfold Datum.Weil
  rw [I.place_iff, h]
  unfold Datum.prime
  rw [deg_conj_iff, deg_pow_iff hf, (I.weil p).2, I.gal]
  have key : ∀ z : L.Z, L.gal z = L.gal x * σ * (L.gal x)⁻¹ → (z ∈ L.sub (translatedEmbedding L x ε) ↔ ∀ a, σ (ε a) = ε a) := fun z e => by
    rw [mem_sub_mv, mem_sub, map_mul, map_mul, map_inv, e]
    simp [mul_assoc]
  exact and_congr_right fun _ => ⟨fun ⟨s, w, d, e⟩ => ⟨w, d, (key _ e).2 s, e⟩, fun ⟨w, d, s, e⟩ => ⟨(key _ e).1 s, w, d, e⟩⟩

theorem gal_fin (g : WeilDeligne p) : L.gal (L.fin p g) = L.gal (L.fin p (g.1, 1)) :=
  AlgEquiv.ext fun a => (L.padic p).injective (by rw [L.gal_fin, L.gal_fin])

theorem fin_mem (g : WeilDeligne p) : L.fin p g ∈ L.sub ε ↔ L.fin p (g.1, 1) ∈ L.sub ε := by
  rw [mem_sub, mem_sub, gal_fin]

theorem Identifies.loc_eq (I : Identifies L D θ) (x : L.Z) {σ : GQ} {g : WeilDeligne p} {c : SU2} (hc : c.val = quaternionMatrix g.2)
    (e : L.gal (L.fin p (g.1, 1)) = L.gal x * σ * (L.gal x)⁻¹) : D.loc ⟨p, hp.out⟩ (θ x) σ c = θ (x⁻¹ * L.fin p g * x) := by
  unfold Datum.loc
  rw [map_mul, map_mul, map_inv, I.fin p g c hc, gal_fin, e, I.gal]

theorem chi_inv (B : L.Bijection ε) (P : Isobaric K) {z : L.Z} (hz : z ∈ L.sub ε) : L.χ ε P z⁻¹ = conj (L.χ ε P z) := by
  obtain ⟨r, hr⟩ := B.parameter P
  have h1 := hr (⟨z, hz⟩ : L.sub ε)⁻¹
  have h2 := hr ⟨z, hz⟩
  rw [map_inv, Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, ← h2] at h1
  exact h1

theorem IsDual.trace_conj {n : ℕ} {ρ : D.Z → Mat n} {P : Isobaric K} (h : IsDual θ ε ρ P) (B : L.Bijection ε) (x : L.Z) {z : L.Z}
    (hz : z ∈ L.sub (translatedEmbedding L x ε)) : (ρ (θ (x⁻¹ * z * x))).trace = L.χ (translatedEmbedding L x ε) P z⁻¹ := by
  rw [mem_sub_mv] at hz
  rw [h _ hz, ← chi_inv B P hz, ← B.move P x]
  congr 1
  group

theorem Identifies.trace_loc (I : Identifies L D θ) {n : ℕ} {ρ : D.Z → Mat n} {P : Isobaric K} (h : IsDual θ ε ρ P) (B : L.Bijection ε) (x : L.Z)
    {σ : GQ} {g : WeilDeligne p} {c : SU2} (hc : c.val = quaternionMatrix g.2) (hg : L.fin p (g.1, 1) ∈ L.sub (translatedEmbedding L x ε))
    (e : L.gal (L.fin p (g.1, 1)) = L.gal x * σ * (L.gal x)⁻¹) :
    (ρ (D.loc ⟨p, hp.out⟩ (θ x) σ c)).trace = L.χ (translatedEmbedding L x ε) P (L.fin p g⁻¹) := by
  rw [I.loc_eq x hc e, h.trace_conj B x ((fin_mem g).2 hg), map_inv]

theorem hasDegree_inv {f : ℕ} (h : Ideal.absNorm v.asIdeal = p ^ f) (g : WeilDeligne p) (j : ℕ) :
    GeneralLinearForms.MainStatements₂.HasDegree v g⁻¹ j ↔ g.1.val.2.toAdd = f * (-(j : ℤ)) := by
  have h1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  have h2 : (g⁻¹).1.val.2.toAdd = -g.1.val.2.toAdd := rfl
  rw [GeneralLinearForms.MainStatements₂.HasDegree, q_eq h, ← pow_mul, ← zpow_natCast, zpow_right_inj₀ (by positivity) h1.ne', h2]
  push_cast
  constructor <;> intro e <;> linarith

theorem Identifies.of_weil (I : Identifies L D θ) {n : ℕ} {ρ : D.Z → Mat n} {P : Isobaric K} (h : IsDual θ ε ρ P) (B : L.Bijection ε) (x : L.Z)
    {σ : GQ} {j : ℕ} (c : SU2) (hσ : D.Weil ε v ⟨p, hp.out⟩ (θ x) σ (-j)) : ∃ g, L.fin p g ∈ L.sub (translatedEmbedding L x ε) ∧ GeneralLinearForms.MainStatements₂.HasDegree v g j ∧
      (ρ (D.loc ⟨p, hp.out⟩ (θ x) σ c)).trace = L.χ (translatedEmbedding L x ε) P (L.fin p g) := by
  obtain ⟨f, hf, hv⟩ := absNorm_of_place ((I.place_iff x).1 hσ.1)
  obtain ⟨-, w, dw, sw, gw⟩ := (I.weil_iff x hf hv _ _).1 hσ
  obtain ⟨e, he⟩ := I.unit
  obtain ⟨y, rfl⟩ := e.surjective c
  exact ⟨(w, y)⁻¹, by rw [map_inv]; exact inv_mem ((fin_mem (w, y)).2 sw), (hasDegree_inv hv (w, y) j).2 dw, I.trace_loc h B x (g := (w, y)) (he y) sw gw⟩

theorem Identifies.to_weil (I : Identifies L D θ) {n : ℕ} {ρ : D.Z → Mat n} {P : Isobaric K} (h : IsDual θ ε ρ P) (B : L.Bijection ε) (x : L.Z)
    (pl : L.IsPlace (translatedEmbedding L x ε) p v) {g : WeilDeligne p} {j : ℕ} (hg : L.fin p g ∈ L.sub (translatedEmbedding L x ε)) (hj : GeneralLinearForms.MainStatements₂.HasDegree v g j) :
    ∃ σ c, D.Weil ε v ⟨p, hp.out⟩ (θ x) σ (-j) ∧ (ρ (D.loc ⟨p, hp.out⟩ (θ x) σ c)).trace = L.χ (translatedEmbedding L x ε) P (L.fin p g) := by
  obtain ⟨g, rfl⟩ := inv_surjective g
  obtain ⟨f, hf, hv⟩ := absNorm_of_place pl
  obtain ⟨e, he⟩ := I.unit
  rw [map_inv, inv_mem_iff, fin_mem] at hg
  have k : L.gal (L.fin p (g.1, 1)) = L.gal x * ((L.gal x)⁻¹ * L.gal (L.fin p (g.1, 1)) * L.gal x) * (L.gal x)⁻¹ := by group
  exact ⟨_, e g.2, (I.weil_iff x hf hv _ _).2 ⟨pl, g.1, (hasDegree_inv hv g j).1 hj, hg, k⟩, I.trace_loc h B x (he g.2) hg k⟩

end MainClauses.ArithmeticGeometry.Param
