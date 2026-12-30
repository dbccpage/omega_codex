import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.CompatibleEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.NarrowProfile

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent Filter Topology Powers Closed MeasureTheory
open Grand (Arith thetaCode HasField Fld)
open Grand.Volume (Exact)
open FormsAsCovers.Close (flow Recurrence AreFrobenius)
open GaussianFoundations.Ideles (DegOne)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [Graph.IsGauss (Fld n)] {Z : GaussianFoundations.Flow}
  {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : DegOne (Fld n) → flow Λ}

theorem _root_.FormsAsCovers.Summit.LieCover.Carries.mono {C D : LieCover Λ} {ψ} (h : C.Carries ψ) (l : C ≤ D) : D.Carries ψ := by
  obtain ⟨Ψ, c, k, rfl⟩ := h
  obtain ⟨f, e⟩ : ∃ f : _ → ℝ, Ψ ∘ C.q = f ∘ D.q := (Function.factorsThrough_iff _).1 fun a b e =>
    congrArg Ψ (mul_inv_eq_one.1 (by simpa using l (a * b⁻¹) (by simp [e])))
  have proper : IsProperMap D.q := isProperMap_iff_isCompact_preimage.2 ⟨D.q.2, fun K k =>
    ((flow Λ).isCompact_preimage_pos (k.image (GaussianFoundations.Flow.continuous_pos _))).of_isClosed_subset (k.isClosed.preimage D.q.2) fun z m => ⟨_, m, D.onto.3 z⟩⟩
  exact ⟨f, (proper.isClosedMap.isQuotientMap D.q.2 D.surjective).continuous_iff.2 (e ▸ c.comp C.q.2), .intro ((Fibres.compact_comp C.onto k).image D.q.2)
    (D.surjective.forall.2 fun z n => (congrFun e z).symm.trans (image_eq_zero_of_notMem_tsupport fun m => n ⟨z, m, rfl⟩)), e⟩

section
variable {L' Ω : Lin} [World L'] [GaussianFoundations.Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] [Products Ω] {R : Realisation (absolute L) L'} {k : SubField Ω} [Exact k] [Wild k]
  {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} (H : ContainsCurveConstants R k σ) (p : Weight Λ)

abbrev Weight.mean (g : flow Λ → ℝ) := (H.banded p.zone).mean (g <| p.graph ·)

theorem Weight.tendsto_mean {g : flow Λ → ℝ} (c : Continuous g) (N : ℕ → _) :
    Tendsto (fun m => integral ((H.banded p.zone).length (N m)) (g <| p.graph ·)) (hyperfilter ℕ) (𝓝 (p.mean H g N)) :=
  (H.banded p.zone).tendsto_mean (ContinuousMap.norm_coe_le_norm (.comp ⟨g, c⟩ p.graph)) N

theorem Weight.mean_affine {f g : flow Λ → ℝ} (c : Continuous f) (d : Continuous g) (a b : ℝ) (N) :
    p.mean H (fun z => f z + a * g z + b) N = p.mean H f N + a * p.mean H g N + b :=
  tendsto_nhds_unique (p.tendsto_mean H (by fun_prop) N) <| (((p.tendsto_mean H c N).add ((p.tendsto_mean H d N).const_mul a)).add_const b).congr fun m => by
    rw [integral_add (Residues.integrable (by fun_prop)) (integrable_const _), integral_add (Residues.integrable (by fun_prop)) (Residues.integrable (by fun_prop))]
    simp [integral_const_mul]

theorem Weight.le_mean {g : flow Λ → ℝ} (c : Continuous g) {a} (l : ∀ z, p.ψ z ≠ 0 → a ≤ g z) (N) : a ≤ p.mean H g N := ge_of_tendsto' (p.tendsto_mean H c N) fun m => by
  simpa using Residues.integral_le (ν := (H.banded p.zone).length (N m)) (f := fun _ => a) (g := (g <| p.graph ·)) (p.graph_mem (isClosed_le continuous_const c) l)

variable (Fr) in
structure Weight.Absorbs (h : Recurrence (Fld n)) (y : ℝ) (C : LieCover Λ) (good : Set (flow Λ → ℝ)) (β : (ℕ → (H.banded p.zone).ring → ℝ) → ℝ) : Prop where
  nonneg (N) : 0 ≤ β N
  le {g a} : h.Holds (C.q ∘ Fr) g → (∀ z, |(flow C.labels).pos z| ≤ y → |g z| ≤ 1) → a ≤ 1 → (∀ χ ∈ good, a ≤ ∫ z, χ z * g (C.q z)) → ∀ N, a ≤ p.mean H (g ∘ C.q) N + β N

variable (Fr) in
def Weight.IsServed (closed : IsClosure k k) (h : Recurrence (Fld n)) (y : ℝ) (ι : Type) (C α η θ γ ε K : ℝ) (F : ℕ → LieCover Λ) (good : ℕ → Set (flow Λ → ℝ))
    (T : ℕ → flow Λ → ℝ) : Prop := ∃ (J : Type) (_ : Countable J) (𝒮 : Ultrafilter J) (_ : Unbounded (𝒮 : Filter J)) (rows shared : Set Site) (count : (rows ∪ shared).Countable)
  (apart : Disjoint rows shared) (V : ℕ → Tuple (trueTame H p.zone count apart 𝒮)) (A : CoverField L) (_ : IsCover A)
  (O : ∀ j, (tames H p.zone count apart closed 𝒮).Over (V j) A) (t : ∀ j, (V j).Test C) (κ : ℕ → _ → ℝ), AreDeterminedTests _ t ι η (α / 192) ∧ (∀ j, (V j).group = (V 0).group) ∧
    (∀ c : ((H.banded p.zone).ground count apart).Cell 𝒮, Tendsto (κ · c.slow) atTop (𝓝 0)) ∧
    (haveI := (tames H p.zone count apart closed 𝒮).isNormal; Exhaust (O · |>.closure) t (α / 4)) ∧
    ∀ (j : ℕ) β, p.Absorbs Fr H h y (F j) (good j) β → ∃ β', Nonempty (TupleDeficitBounds ι (O j) (t j) j η θ γ ε α β' fun N => p.mean H (T j) N - K * β N - α - κ j N)

end

variable {P : Type} [Grand.Limit.Divisors P] {S : Finset (GaussianFoundations.Ideles.Place (Fld n))} {pr : P → Graph.Pair n}

theorem exists_decomposition (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (ι : Type) [Fintype ι] {C α η θ γ : ℝ} (a : α ∈ Set.Ioc 0 1) (one : 1 ≤ C) (pos : 0 < η) (gp : 0 < γ)
    (fine : (4 * C + 1) * θ ≤ η) (tiny : 6 * C * η ≤ α) (frob : AreFrobenius Λ Fr) (h : Recurrence (Fld n)) (B : Fibres.TowerBands Fr S pr)
    (nested : ∀ i, ∀ᶠ j in atTop, B.C i ≤ B.C j) (y : ℝ) : ∀ᶠ ε in 𝓝[>] 0, ∀ K > 0, ∀ ψ : (B.profiles y).Ψ, ∃ (m : ℕ → ℕ) (w : ∀ j, Fin (m j) → ℝ) (χ : ∀ j, Fin (m j) → _),
    (∀ j, (B.profiles y).IsMean ψ (w j) (χ j)) ∧ ∃ j₀, (∀ j ≥ j₀, (B.C j).Carries ψ.1 ∧ ∀ i, (B.C j).Carries (χ j i).1) ∧
    ∀ {L' Ω : Lin} [World L'] [GaussianFoundations.Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] [Products Ω] {R : Realisation (absolute L) L'} {k : SubField Ω} [Exact k] [Wild k]
      {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} (H : ContainsCurveConstants R k σ) (closed : IsClosure k k) {X J : Type} (𝓕 : ℕ → Filter X) (bad : ∀ j, Finset (Fin (m j))) (T : ℕ → X → C(flow Λ, ℝ)) {D}
      {U : J → Set ℝ}, Emb k₀ k.lin → (∀ j, 2 * K * ∑ i ∈ bad j, w j i ≤ α) → (∀ j, ∀ᶠ x in 𝓕 j, ∀ z, ψ.1 z ≠ 0 → |T j x z| ≤ D) → (∀ u, IsOpen (U u)) → Set.Icc (-y) y ⊆ ⋃ u, U u →
      (∀ u (p : Weight Λ) (j : ℕ → ℕ) (G : ℕ → X → Prop), (∀ l, j₀ + l ≤ j l ∧ (B.C (j l)).Carries p.ψ ∧ ∃ᶠ x in 𝓕 (j l), G l x) → (flow Λ).pos '' tsupport p.ψ ⊆ U u ∩ Set.Icc (-y) y →
        ∃ x : ℕ → X, (∀ l, G l (x l)) ∧ p.IsServed Fr H closed h y ι C α η θ γ ε K (B.C <| j ·) (fun l => (χ (j l) · |>.1) '' {i | i ∉ bad (j l)}) fun l => T (j l) (x l)) →
      ∀ᶠ j in atTop, ∀ᶠ x in 𝓕 j, ∫ z, ψ.1 z * T j x z ≤ 12 * α := by
  filter_upwards [eventually_small (Λ := Λ) k₀ ι a one pos gp fine tiny] with ε main K K0 ψ
  obtain ⟨j₀, late⟩ := eventually_atTop.1 (ψ.2.level.elim fun i on => (nested i).mono fun j => LieCover.Carries.mono (C := B.C i) on)
  have each (j) (on : (B.C j).Carries ψ.1) : ∃ (m : ℕ) (w : Fin m → ℝ) (χ : _), (B.profiles y).IsMean ψ w χ ∧ (∀ i, (B.C j).Carries (χ i).1) ∧
      ∀ bad : Finset (Fin m), ∃ e : C(flow Λ, ℝ), (∀ z, ψ.1 z ≠ 0 → e z ∈ Set.Icc 0 1) ∧ ∫ z, ψ.1 z * e z = ∑ i ∈ bad, w i ∧ ∀ C, C = B.C j → ∀ g, h.Holds (C.q ∘ Fr) g →
        (∀ z, |(flow C.labels).pos z| ≤ y → |g z| ≤ 1) → ∀ a ≤ 1, (∀ i ∉ bad, a ≤ ∫ z, (χ i).1 z * g (C.q z)) → ∀ z, ψ.1 z ≠ 0 → a ≤ g (C.q z) + α / K + 2 * e z := by
    obtain ⟨Ψ, c, k, e⟩ := on
    obtain ⟨m, w, χ, mean, on, H⟩ := B.exists_fine frob h ψ c k e (div_pos a.1 K0)
    refine ⟨m, w, χ, mean, on, fun bad => ?_⟩
    obtain ⟨u, mem, total, le⟩ := H bad
    refine ⟨u.comp (B.C j).q, fun z n => mem _ (by rwa [e] at n), total, ?_⟩
    rintro _ rfl g holds b a one good z n
    refine le g holds (fun z m => b z (closure_minimal (t := {z | |GaussianFoundations.Flow.pos _ z| ≤ y}) ((B.C j).surjective.forall.2 fun z n => ?_) (isClosed_le (by fun_prop) (by fun_prop)) m))
      a one good _ (by rwa [e] at n)
    exact (congrArg abs ((B.C j).onto.3 z)).trans_le (ψ.2.near z (by rwa [e]))
  choose m w χ mean on near using fun j => each _ (late (max j j₀) (le_max_right ..))
  refine ⟨m, w, χ, mean, j₀, fun j l => ⟨late j l, by simpa only [max_eq_left l] using on j⟩, ?_⟩
  intro L' Ω _ _ _ _ _ _ R k _ _ σ H closed X J 𝓕 bad T D U hard few le o cover served
  choose e mem total absorbs using fun j => near j (bad j)
  let f (l : ℕ × X) : C(flow Λ, ℝ) := ⟨fun z => T l.1 l.2 z + -(2 * K) * e l.1 z + -(2 * α), by fun_prop⟩
  have inside : (flow Λ).pos '' tsupport ψ.1 ⊆ Set.Icc (-y) y :=
    Set.image_subset_iff.2 (closure_minimal (fun z n => abs_le.1 (ψ.2.near z n)) (isClosed_Icc.preimage (flow Λ).continuous_pos))
  refine eventually_bind.1 <| (Weight.eventually_of_narrow (l := atTop.bind fun j => (𝓕 j).map (j, ·)) ⟨ψ.1, ψ.2.compact.1, ψ.2.compact.2, ψ.2.nonneg, ψ.2.total⟩ (f := f) (c := 9 * α) o (inside.trans cover)
    fun u p v c sub eq => ?_).mono (q := fun l => ∫ z, ψ.1 z * T l.1 l.2 z ≤ 12 * α) fun l small => ?_
  swap
  · have int (g : C(flow Λ, ℝ)) : Integrable fun z => ψ.1 z * g z := (ψ.2.compact.1.mul g.2).integrable_of_hasCompactSupport ψ.2.compact.2.mul_right
    have : ∫ z, ψ.1 z * f l z = (∫ z, ψ.1 z * T l.1 l.2 z) + -(2 * K) * (∫ z, ψ.1 z * e l.1 z) + -(2 * α) * ∫ z, ψ.1 z := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (int _) ((int _).const_mul _), ← integral_add (by exact (int _).add ((int _).const_mul _))
        (.const_mul (by simpa using int 1) _)]
      congr 1 with z; simp [f]; ring
    rw [total, ψ.2.total] at this; linarith [few l.1, this.symm.trans_le small]
  have old {z} (n : p.ψ z ≠ 0) : ψ.1 z ≠ 0 := left_ne_zero_of_mul ((eq z).symm.trans_ne n)
  by_contra no
  choose j large often using fun l => frequently_atTop.1 (not_eventually.1 (mt eventually_bind.2 no)) (j₀ + l)
  obtain ⟨x, fails, J, _, 𝒮, _, rows, shared, count, apart, V, A, _, O, t, κ, robust, group, fades, exhaust, storey⟩ := served u p j
    (fun l x => ¬∫ z, p.ψ z * f (j l, x) z ≤ 9 * α ∧ ∀ z, ψ.1 z ≠ 0 → |T (j l) x z| ≤ D) (fun l =>
    let ⟨Ψ, d, k, e⟩ := late (j l) (by linarith [large l]); ⟨large l, ⟨fun z => Ψ z * v (GaussianFoundations.Flow.pos _ z), by fun_prop, k.mul_right,
      funext fun z => (eq z).trans congr($e z * v $(((B.C (j l)).onto.3 z).symm))⟩, (frequently_map.1 (not_eventually.1 (often l))).and_eventually (le _)⟩) <| Set.subset_inter
    ((Set.image_subset_iff.2 (closure_minimal (t := (flow Λ).pos ⁻¹' tsupport v) (fun z n => subset_tsupport v (right_ne_zero_of_mul ((eq z).symm.trans_ne n)))
      ((isClosed_tsupport v).preimage (flow Λ).continuous_pos))).trans sub) ((Set.image_mono (closure_mono fun _ => old)).trans inside)
  choose β S using fun l => storey l (fun N => 2 * p.mean H (e (j l)) N + α / K) ⟨fun N => by
    linarith [p.le_mean H (e (j l)).continuous (fun z n => (mem _ z (old n)).1) N, div_pos a.1 K0], fun {g a} holds b one good N => by
      rw [← add_assoc, ← p.mean_affine H (holds.1.comp (map_continuous (B.C _).q)) (e _).continuous]
      exact p.le_mean H (by have := holds.1; fun_prop) (fun z n => (absorbs (j l) _ (by rw [max_eq_left (by linarith [large l])]) g holds b a one
        (fun i m => good _ ⟨i, m, rfl⟩) z (old n)).trans_eq (add_right_comm ..)) N⟩
  refine (main (O := O) (β := β) (f := fun l => f (j l, x l)) (D := D + 2 * K + 2 * α) hard robust fades (fun l => cast (congrArg _ (funext fun N => ?_)) (S l).some) (fun l => ?_) exhaust
    fun l z n => ?_).exists.elim (fails · |>.1)
  · refine congrArg (· - _) (.trans ?_ (p.mean_affine H (T (j l) (x l)).continuous (e (j l)).continuous _ _ N).symm)
    linear_combination -mul_div_cancel₀ α K0.ne'
  · exact .of_forall fun i => ((group i).trans (group l).symm).le
  have := abs_le.1 ((fails l).2 z (old n)); have i := mem (j l) z (old n)
  exact abs_le.2 ⟨by dsimp [f]; nlinarith [i.2], by dsimp [f]; nlinarith [i.1, a.1]⟩

end FormsAsCovers.Summit.Prime
