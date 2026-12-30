import Gln.GaussianModel.SteinbergRankThree.Labels.Approximate.JetAction
import Gln.GaussianModel.SteinbergRankThree.Labels.Formulas.Main
import Gln.GaussianModel.SteinbergRankThree.Labels.NormalBasis.Defs

noncomputable section

namespace SteinbergRankThree.Near
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Topology

variable [Datum] {σ : Scale} {ι κ P : Type} [Finite ι] [Finite κ] [Leaf P] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]
  {Γ H : Type} [Group Γ] [MulAction Γ P] [LeafAction P Γ] [MulAction Γ H] [TopologicalSpace H] {A B : P → K.Sub κ} {ε : ℝ}

theorem hasLim (h : IsSlow A) : HasLim A := let ⟨_, c, o⟩ := h.exists_on; .of_on c o

variable (P K) in
def slowClass : Class (FieldUltrapower (point P) K) where
  Mem Y := ∃ A, IsSlow A ∧ ulim (point P) A = Y
  top := ⟨_, .const ⊤, ultralimit_top₂⟩
  inf := by rintro _ _ _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩; have := hasLim a; have := hasLim b; exact ⟨_, a.inf b, ultralimit_inf A B⟩
  map := by rintro _ _ _ _ f _ ⟨A, a, rfl⟩; have := hasLim a; exact ⟨_, a.map f, ultralimit_map₂ A f⟩
  comap := by rintro _ _ _ _ f _ ⟨A, a, rfl⟩; have := hasLim a; exact ⟨_, a.comap f, ultralimit_comap A f⟩

variable (P K) in
def field : SubField (FieldUltrapower (point P) K) := ⟨(slowClass P K).closure, Class.closed_closure _, fun g _ h => map_mem_closure (perm g).continuous h <| by
  rintro _ ⟨A, a, rfl⟩; have := hasLim a; exact ⟨_, a.perm g, ultralimit_perm A g⟩⟩

def element (A : P → K.Sub κ) : (field P K).lin.Sub κ := (field P K).toLin (ulim (point P) A)

theorem field_ultralimit (h : IsSlow A) : field P K (ulim (point P) A) := (slowClass P K).le_closure ⟨A, h, rfl⟩

theorem incl_element (h : IsSlow A) : (field P K).incl (element A) = ulim (point P) A := SubField.incl_toLin (field_ultralimit h)

theorem element_eq (h : IsSlow A) {Y} (e : ulim (point P) A = (field P K).incl Y) : element A = Y := by simp [element, e]

theorem dist_element (a : IsSlow A) (b : IsSlow B) : dist (element A) (element B) = dist (ulim (point P) A) (ulim (point P) B) := by
  rw [← incl_element a, ← incl_element b, Emb.dist_eq]

theorem exists_element (Y : (field P K).lin.Sub κ) (p : 0 < ε) : ∃ A, IsSlow A ∧ dist (element A) Y < ε := by
  obtain ⟨_, ⟨A, a, rfl⟩, l⟩ := Class.closure_iff.1 ((field P K).incl_mem Y) ε p
  exact ⟨A, a, by rwa [← incl_element a, Emb.dist_eq, dist_comm] at l⟩

theorem ext_element {f g : (field P K).lin.Sub κ → (field P K).lin.Sub κ} (h : ∀ A, IsSlow A → f (element A) = g (element A))
    (c : Continuous f := by fun_prop) (c' : Continuous g := by fun_prop) : ∀ Y, f Y = g Y := fun Y =>
  (isClosed_eq c c').closure_subset (Metric.mem_closure_iff.2 fun _ p => let ⟨A, a, l⟩ := exists_element Y p; ⟨_, h A a, by rwa [dist_comm]⟩)

theorem tendsto_rk_element (h : IsSlow A) : Tendsto (fun z => rk (A z)) (generic P) (𝓝 (rk (element A))) := by
  obtain ⟨r, t⟩ := h.exists_tendsto; have := hasLim h
  rwa [← (field P K).incl.rk_eq, incl_element h, rk_ultralimit_eq (t.mono_left point_le)]

theorem element_inf (a : IsSlow A) (b : IsSlow B) : (element fun z => A z ⊓ B z) = element A ⊓ element B :=
  have := hasLim a; have := hasLim b; element_eq (a.inf b) (by simp [incl_element, a, b])

theorem element_map (a : IsSlow A) (f : Mat κ ι) : (element fun z => (A z).map f) = (element A).map f :=
  have := hasLim a; element_eq (a.map f) (by simp [incl_element a])

theorem element_comap (a : IsSlow A) (f : Mat ι κ) : (element fun z => (A z).comap f) = (element A).comap f :=
  have := hasLim a; element_eq (a.comap f) (by simp [incl_element a])

theorem element_perm (a : IsSlow A) (g) : (element fun z => perm g (A z)) = perm g (element A) :=
  have := hasLim a; element_eq (a.perm g) (by simp [incl_element a])

variable (P K) in
def constants : SitedFieldEmbedding K (field P K).lin := (udiag (point P) K).codRestrict _ fun _ _ X => field_ultralimit (.const X)

theorem constants_eq (X : K.Sub κ) : constants P K X = element fun _ => X := rfl

theorem incl_constants (X : K.Sub κ) : (field P K).incl (constants P K X) = udiag (point P) K X := incl_element (.const X)

variable (P) in
theorem isProjection (γ : Γ) : IsProjection fun z : P => γ • z := .smul LeafAction.isFn γ

variable (P K) in
theorem exists_shift (γ : Γ) : ∃ ρ : SitedFieldEmbedding (field P K).lin (field P K).lin,
    ∀ {κ : Type} [Finite κ] {A : P → K.Sub κ}, IsSlow A → ρ (element A) = element fun z => A (γ • z) := by
  have p := isProjection P γ
  let m : Matching (field P K).lin (field P K).lin := by
    refine ⟨fun X Y => ∃ A, IsSlow A ∧ element A = X ∧ (element fun z => A (γ • z)) = Y, ⟨_, .const ⊤, by simp [← constants_eq]⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ _ _ _ _ _ ⟨A, a, rfl, rfl⟩ ⟨B, b, rfl, rfl⟩; exact ⟨_, a.inf b, element_inf a b, element_inf (a.comp p) (b.comp p)⟩
    · rintro _ _ _ _ f _ _ ⟨A, a, rfl, rfl⟩; exact ⟨_, a.map f, element_map a f, element_map (a.comp p) f⟩
    · rintro _ _ _ _ f _ _ ⟨A, a, rfl, rfl⟩; exact ⟨_, a.comap f, element_comap a f, element_comap (a.comp p) f⟩
    · rintro _ _ _ _ ⟨A, a, rfl, rfl⟩
      exact tendsto_nhds_unique (tendsto_rk_element (a.comp p)) ((tendsto_rk_element a).comp (tendsto_generic_smul LeafAction.isFn γ))
  obtain ⟨φ, h⟩ := m.exists_pEmb le_rfl
  let ψ := φ.closure.compEmb (.id _) fun _ _ Y => Class.closure_iff.2 fun _ p =>
    let ⟨A, a, l⟩ := exists_element Y p; ⟨_, ⟨_, A, a, rfl, rfl⟩, by rwa [dist_comm]⟩
  have e {κ : Type} [Finite κ] {A : P → K.Sub κ} (a : IsSlow A) : ψ (element A) = element fun z => A (γ • z) :=
    (φ.closure_apply ⟨_, A, a, rfl, rfl⟩).trans (h ⟨A, a, rfl, rfl⟩)
  exact ⟨⟨ψ, fun g => ext_element fun A a => by rw [← element_perm a, e a, e (a.perm g), element_perm (a.comp p)]⟩, e⟩

variable (P K) in
def shift (γ : Γ) : SitedFieldEmbedding (field P K).lin (field P K).lin := (exists_shift P K γ).choose

theorem shift_element (γ : Γ) (a : IsSlow A) : shift P K γ (element A) = element fun z => A (γ • z) := (exists_shift P K γ).choose_spec a

theorem swaps : (constants P K).range.Swaps ⊤ := fun g R c f _ _ Y _ ε p => by
  obtain ⟨A, a, l⟩ := exists_element Y (ε := ε / 3) (by positivity)
  obtain ⟨ρ, r⟩ := exists_region_point P
  obtain ⟨Θ, o, k, h⟩ := a.exists_swap c f ρ (ε := ε / 3) (by positivity)
  have := hasLim a
  have : dist (turn (constants P K Θ) (element A)) (perm g (element A)) ≤ ε / 3 := by
    rw [← (field P K).incl.dist_eq]; simpa [-Emb.dist_eq, incl_constants, incl_element a] using dist_ultralimit_le (r.mono h)
  have t := dist_triangle4 (turn (constants P K Θ) Y) (turn (constants P K Θ) (element A)) (perm g (element A)) (perm g Y)
  rw [dist_turn (k.hom (constants P K).toHom), Emb.dist_eq, dist_comm Y] at t
  exact ⟨_, SitedFieldEmbedding.range_self _ Θ, SitedFieldEmbedding.on _ o, k.hom (constants P K).toHom, by linarith⟩

theorem separates (h : Separated P K Γ H) : Separates H (constants P K).range (shift P K (Γ := Γ)) where
  packings := (constants P K).rich_range.packings
  swaps := swaps
  one := SitedFieldEmbedding.ext fun _ _ => ext_element fun A a => by simp [shift_element _ a]
  mul γ δ := SitedFieldEmbedding.ext fun _ _ => ext_element fun A a => by simp [shift_element _ a, shift_element _ (a.comp (isProjection P γ)), mul_smul]
  fix := by rintro _ _ γ _ ⟨X, -, rfl⟩; exact shift_element γ (.const X)
  separate {g g'} n := by
    obtain ⟨A, a, t⟩ := h g g' n
    obtain ⟨ρ, r⟩ := exists_region_point P
    have (g : H) := hasLim (a.slow g)
    refine ⟨fun g => element (A g), continuous_iff_continuousAt.2 fun g => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p =>
      (a.continuous g ρ ε p).mono fun g' l => (dist_element (a.slow g') (a.slow g)).trans_le (dist_ultralimit_le (r.mono l)),
      fun γ g => by simp [shift_element _ (a.slow _), a.smul], fun e => t ?_⟩
    have u (g : H) := tendsto_rk_element (a.slow g)
    have := ((((u g).sub (tendsto_rk_element ((a.slow g).inf (a.slow g')))).const_mul 2).add (u g')).sub (u g)
    simpa [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, element_inf (a.slow g) (a.slow g'), show element _ = element _ from e] using this

end SteinbergRankThree.Near
