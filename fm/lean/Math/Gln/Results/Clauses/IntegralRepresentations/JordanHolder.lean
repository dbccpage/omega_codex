import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField Polynomial Filter Matrix
open scoped Classical

namespace AdicJordanHolder

section
variable {G k : Type} [Field k]

theorem iso_trans {a b c : ℕ} {A : G → Mat a k} {B : G → Mat b k} {C : G → Mat c k} (h : Iso A B) (h' : Iso B C) : Iso A C := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, fun g x => by simp [he, hf]⟩

theorem iso_symm {a b : ℕ} {A : G → Mat a k} {B : G → Mat b k} (h : Iso A B) : Iso B A := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun g x => e.injective (by simp [he])⟩

theorem exists_split [Group G] (hs : St_series) (hf : St_flag_charpoly) {n : ℕ} (B : G →* Mat n k) :
    ∃ (r : ℕ) (d : Fin r → ℕ) (T : ∀ i, G →* Mat (d i) k), (∀ i, Irred (T i)) ∧ ∀ g, (B g).trace = ∑ i, (T i g).trace := by
  obtain ⟨r, V, d, T, P, Q, h0, h1, h⟩ := hs G k n B
  choose hirr _ hst honto hcomm hker using h
  exact ⟨r, d, T, hirr, fun g => (hf k n r (B g) V d (fun i => T i g) (fun i => (P i).mulVecLin) h0 h1
    fun i => ⟨hst i g, honto i, hcomm i g, hker i⟩).2⟩

theorem iso_of_summand [Group G] [IsAlgClosed k] [CharZero k] (hs : St_series) (hf : St_flag_charpoly) (hu : St_split_unique)
    {I : Type} [Fintype I] {m : I → ℕ} (T : ∀ i, G →* Mat (m i) k) (hT : ∀ i, Irred (T i)) {d e : ℕ} (U : G →* Mat d k) (hU : Irred U)
    (B : G →* Mat e k) (h : ∀ g, ∑ i, (T i g).trace = (U g).trace + (B g).trace) : ∃ i, Iso U (T i) := by
  obtain ⟨r, d', S, hS, hB⟩ := exists_split hs hf B
  let F : Option (Fin r) → Σ a, G →* Mat a k := fun o => o.elim ⟨d, U⟩ fun j => ⟨d' j, S j⟩
  obtain ⟨f, hiso⟩ := hu G k (Option (Fin r)) I (fun o => (F o).1) m (fun o => (F o).2) T
    (by rintro (_ | j); exacts [hU, hS j]) hT (fun g => by rw [h, hB, Fintype.sum_option]; rfl)
  exact ⟨f none, hiso none⟩

end

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {n d : ℕ}

omit [NumberField K] in
theorem toHom_eq_one (ρ : Rep K ℓ n) (σ : Gal K) : ρ.toHom σ = 1 ↔ ρ.mat σ = 1 := Units.val_eq_one.symm

def ofHom (f : Gal K →* Mat n (PadicAlgCl ℓ)) (hc : Continuous f)
    (hu : ∀ᶠ v : Place K in cofinite, ∀ 𝔓, IsPrimeOver 𝔓 v → ∀ σ, InInertiaOf 𝔓 σ → f σ = 1) : Rep K ℓ n where
  toHom := ⟨f.toHomUnits, Units.continuous_iff.2 ⟨hc, hc.comp continuous_inv⟩⟩
  unramified := hu.mono fun _ h 𝔓 h𝔓 σ hσ => Units.ext (h 𝔓 h𝔓 σ hσ)

theorem exists_series (hs : St_series) (ρ : Rep K ℓ n) : Nonempty ρ.Series := by
  obtain ⟨r, V, d, T, P, Q, h0, h1, h⟩ := hs (Gal K) _ n ρ.hom.toMonoidHom
  choose hirr hlin hst honto hcomm hker using h
  have hc (i) : Continuous (T i) :=
    ((continuous_const.matrix_mul ρ.hom.continuous).matrix_mul continuous_const).congr fun g => (hlin i g).symm
  have hone (i σ) (hσ : ρ.toHom σ = 1) : T i σ = 1 := by
    have : ρ.hom.toMonoidHom σ = 1 := (toHom_eq_one ρ σ).1 hσ
    rw [← map_one (T i), hlin, hlin, this, map_one]
  exact ⟨⟨r, V, h0, h1, d, fun i => ofHom (T i) (hc i) (ρ.unramified.mono fun _ h 𝔓 h𝔓 σ hσ => hone i σ (h 𝔓 h𝔓 σ hσ)), hirr,
    fun i => ⟨(P i).mulVecLin, ⟨hst i, honto i, hcomm i⟩, hker i⟩⟩⟩

omit [NumberField K] in
theorem series_charpoly (hf : St_flag_charpoly) {ρ : Rep K ℓ n} (c : ρ.Series) (σ : Gal K) :
    (ρ.mat σ).charpoly = ∏ i, ((c.factor i).mat σ).charpoly ∧ (ρ.mat σ).trace = ∑ i, ((c.factor i).mat σ).trace := by
  choose π hπ hker using c.quotient
  exact hf _ n c.r (ρ.mat σ) c.V c.dim (fun i => (c.factor i).mat σ) π c.first c.last
    fun i => ⟨(hπ i).stable σ, (hπ i).onto, (hπ i).comm σ, hker i⟩

omit [NumberField K] in
theorem factor_eq_one {ρ : Rep K ℓ n} (c : ρ.Series) (σ : Gal K) (h : ρ.toHom σ = 1) (i) : (c.factor i).toHom σ = 1 := by
  rw [toHom_eq_one] at h ⊢
  obtain ⟨π, hπ, -⟩ := c.quotient i
  refine Matrix.ext_iff_mulVec.2 fun y => ?_
  obtain ⟨x, hx, rfl⟩ : y ∈ (c.V i.succ).map π := hπ.onto ▸ Submodule.mem_top
  rw [← hπ.comm σ x hx, h, one_mulVec, one_mulVec]

omit [NumberField K] in
theorem constituent_of_iso (hi : St_iso_charpoly) {ρ : Rep K ℓ n} (c : ρ.Series) {U : Rep K ℓ d} {i} (h : U.IsIso (c.factor i)) :
    U.IsConstituent ρ := by
  have h' : Iso (c.factor i).mat U.mat := iso_symm h
  refine ⟨(hi _ _ _ _ _ _ h').2.2.1 (c.irreducible i), ?_⟩
  obtain ⟨e, he⟩ := h'
  obtain ⟨π, hπ, -⟩ := c.quotient i
  refine ⟨c.V i.succ, e.toLinearMap ∘ₗ π, hπ.stable, ?_, fun σ x hx => ?_⟩
  · rw [Submodule.map_comp, hπ.onto, Submodule.map_top, LinearEquiv.range]
  · simp [hπ.comm σ x hx, he]

theorem summand_of_constituent (hq : St_subquotient) {ρ : Rep K ℓ n} {U : Rep K ℓ d} (h : U.IsConstituent ρ) :
    ∃ (e : ℕ) (B : Gal K →* Mat e (PadicAlgCl ℓ)), ∀ σ, (ρ.mat σ).trace = (U.mat σ).trace + (B σ).trace := by
  obtain ⟨-, V, π, hπ⟩ := h
  exact hq (Gal K) _ n d ρ.hom.toMonoidHom U.hom.toMonoidHom V π hπ.stable hπ.onto hπ.comm

theorem factor_of_summand (hs : St_series) (hf : St_flag_charpoly) (hu : St_split_unique) {ρ : Rep K ℓ n} (c : ρ.Series)
    {U : Rep K ℓ d} (hU : U.IsIrreducible)
    (h : ∃ (e : ℕ) (B : Gal K →* Mat e (PadicAlgCl ℓ)), ∀ σ, (ρ.mat σ).trace = (U.mat σ).trace + (B σ).trace) :
    ∃ i, U.IsIso (c.factor i) := by
  obtain ⟨e, B, h⟩ := h
  exact iso_of_summand hs hf hu (fun i => (c.factor i).hom.toMonoidHom) c.irreducible U.hom.toMonoidHom hU B
    fun σ => (series_charpoly hf c σ).2.symm.trans (h σ)

theorem series_unique (hf : St_flag_charpoly) (hu : St_split_unique) {ρ : Rep K ℓ n} (c : ρ.Series) {J : Type} [Fintype J] {m : J → ℕ}
    (T : ∀ j, Rep K ℓ (m j)) (hT : ∀ j, (T j).IsIrreducible) (h : ∀ σ, (ρ.mat σ).trace = ∑ j, ((T j).mat σ).trace) :
    ∃ e : Fin c.r ≃ J, ∀ i, Iso (c.factor i).mat (T (e i)).mat :=
  hu (Gal K) _ _ J c.dim m (fun i => (c.factor i).hom.toMonoidHom) (fun j => (T j).hom.toMonoidHom) c.irreducible hT
    fun σ => (series_charpoly hf c σ).2.symm.trans (h σ)

theorem count_eq (hf : St_flag_charpoly) (hu : St_split_unique) (hi : St_iso_charpoly) {ρ : Rep K ℓ n} (c c' : ρ.Series) (k : ℕ) :
    c.count k = c'.count k := by
  obtain ⟨e, he⟩ := series_unique hf hu c c'.factor c'.irreducible fun σ => (series_charpoly hf c' σ).2
  exact Nat.card_congr (e.subtypeEquiv fun i => ⟨(hi _ _ _ _ _ _ (he i)).2.2.2.2 _, (hi _ _ _ _ _ _ (iso_symm (he i))).2.2.2.2 _⟩)

variable {I : Type} {m : I → ℕ}

theorem exists_directSum [Finite I] (U : ∀ i, Rep K ℓ (m i)) : ∃ (n : ℕ) (ρ : Rep K ℓ n), ρ.IsDirectSum U := by
  have := Fintype.ofFinite I
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i, Fin (m i))
  let b : (∀ i, Mat (m i) (PadicAlgCl ℓ)) →* Mat n (PadicAlgCl ℓ) :=
    (reindexAlgEquiv (PadicAlgCl ℓ) (PadicAlgCl ℓ) e).toMonoidHom.comp (blockDiagonal'RingHom (fun i => Fin (m i)) _).toMonoidHom
  let u : Gal K →* ∀ i, Mat (m i) (PadicAlgCl ℓ) := MonoidHom.pi fun i => (U i).hom.toMonoidHom
  refine ⟨n, ofHom (b.comp u) ?_ ?_, e, fun σ => rfl⟩
  · exact (continuous_pi fun i => (U i).hom.continuous).matrix_blockDiagonal'.matrix_reindex e e
  · filter_upwards [eventually_all.2 fun i => (U i).unramified] with v h 𝔓 h𝔓 σ hσ
    have : u σ = 1 := funext fun i => (toHom_eq_one (U i) σ).1 (h i 𝔓 h𝔓 σ hσ)
    rw [MonoidHom.comp_apply, this, map_one]

omit [NumberField K] in
theorem directSum_trace [Fintype I] {U : ∀ i, Rep K ℓ (m i)} {ρ : Rep K ℓ n} (h : ρ.IsDirectSum U) (σ : Gal K) :
    (ρ.mat σ).trace = ∑ i, ((U i).mat σ).trace := by
  obtain ⟨e, he⟩ := h
  rw [he, ← trace_blockDiagonal']
  exact e.symm.sum_comp fun x => blockDiagonal' (fun i => (U i).mat σ) x x

theorem mat_pow (ρ : Rep K ℓ n) (σ : Gal K) (j : ℕ) : ρ.mat (σ ^ j) = ρ.mat σ ^ j := map_pow ρ.hom σ j

theorem directSum_charpoly (ht : St_charpoly_of_traces) [Fintype I] {U : ∀ i, Rep K ℓ (m i)} {ρ : Rep K ℓ n} (h : ρ.IsDirectSum U)
    (σ : Gal K) : (ρ.mat σ).charpoly = ∏ i, ((U i).mat σ).charpoly := by
  simpa using ht _ Unit I (fun _ => n) m (fun _ => ρ.mat σ) (fun i => (U i).mat σ)
    fun j => by simpa [mat_pow] using directSum_trace h (σ ^ j)

omit [NumberField K] in
theorem directSum_eq_one {U : ∀ i, Rep K ℓ (m i)} {ρ : Rep K ℓ n} (h : ρ.IsDirectSum U) (σ : Gal K) (hσ : ∀ i, (U i).toHom σ = 1) :
    ρ.toHom σ = 1 := by
  obtain ⟨e, he⟩ := h
  have : (fun i => (U i).mat σ) = 1 := funext fun i => (toHom_eq_one (U i) σ).1 (hσ i)
  rw [toHom_eq_one, he, this]
  simp

end AdicJordanHolder

open AdicJordanHolder in
theorem series_facts (h₁ : St_series) (h₂ : St_flag_charpoly) (h₃ : St_split_unique) (h₄ : St_iso_charpoly) (h₅ : St_subquotient)
    (h₆ : St_charpoly_of_traces) : St_series_facts := by
  intro K _ _ ℓ _
  have key {n d} (ρ : Rep K ℓ n) (c : ρ.Series) (U : Rep K ℓ d) : U.IsConstituent ρ ↔ ∃ i, U.IsIso (c.factor i) :=
    ⟨fun h => factor_of_summand h₁ h₂ h₃ c h.1 (summand_of_constituent h₅ h), fun ⟨_, h⟩ => constituent_of_iso h₄ c h⟩
  refine
    { series := exists_series h₁
      charpoly := fun ρ c σ => ⟨(series_charpoly h₂ c σ).1, (series_charpoly h₂ c σ).2, factor_eq_one c σ⟩
      constituent := key
      constituent_iff := fun ρ U => ⟨fun h => ⟨h.1, summand_of_constituent h₅ h⟩, fun h => ?_⟩
      count := fun _ => count_eq h₂ h₃ h₄
      directSum := exists_directSum
      of_directSum := fun U _ ρ h => ⟨fun σ => ⟨directSum_charpoly h₆ h σ, directSum_trace h σ, directSum_eq_one h σ⟩, fun T => ?_⟩ }
  · obtain ⟨c⟩ := exists_series h₁ ρ
    exact (key ρ c U).2 (factor_of_summand h₁ h₂ h₃ c h.1 h.2)
  · obtain ⟨c⟩ := exists_series h₁ ρ
    have s (i) : (U i).Series := (exists_series h₁ (U i)).some
    obtain ⟨e, he⟩ := series_unique h₂ h₃ c (fun x : Σ i, Fin (s i).r => (s x.1).factor x.2) (fun x => (s x.1).irreducible x.2) fun σ => by
      rw [directSum_trace h, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun i _ => (series_charpoly h₂ (s i) σ).2
    calc T.IsConstituent ρ ↔ ∃ i, T.IsIso (c.factor i) := key ρ c T
      _ ↔ ∃ x : Σ i, Fin (s i).r, T.IsIso ((s x.1).factor x.2) :=
        e.exists_congr fun i => ⟨fun h => iso_trans h (he i), fun h => iso_trans h (iso_symm (he i))⟩
      _ ↔ ∃ i, T.IsConstituent (U i) := Sigma.exists.trans (exists_congr fun i => (key (U i) (s i) T).symm)

theorem basics (h₁ : St_series_facts) (h₂ : St_frobenius) (h₃ : St_local) (h₄ : St_places) (h₅ : St_embedding) (h₆ : St_cyclotomic) :
    St_basics := fun K _ _ ℓ _ =>
  { embedding := (h₅ ℓ).1
    frobenius := fun v => by
      obtain ⟨⟨𝔓, h𝔓⟩, h, -⟩ := h₂ K v
      obtain ⟨σ, hσ⟩ := h 𝔓 h𝔓
      exact ⟨σ, 𝔓, h𝔓, hσ⟩
    good := (h₄ K).good ℓ
    series := (h₁ K ℓ).series
    constituent := (h₁ K ℓ).constituent
    count := (h₁ K ℓ).count
    directSum := (h₁ K ℓ).directSum
    localPolynomial := fun ρ v => (h₃ K ℓ _ ρ v).1
    unramified := fun ρ v => (h₃ K ℓ _ ρ v).2
    cyclotomic := (h₆ K ℓ).2 }

end MainClauses.IntegralRep
