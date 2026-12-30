import Gln.GaussianModel.MaassForms.TwoLegs.Square.InducedIdeleClasses
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MeasureTheory
open scoped ENNReal

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Y Z : Flow} {ι : Type} [Finite ι] {θ : Classes D Y} {A : Y → L.Sub ι}

theorem window_length {S : Set (PrimePlace L)} {a : ℝ} {c : ℝ≥0∞} (h : ∀ᶠ P in atTop, window D a P S ≤ c) (n : ℕ) {ℓ} (l : ℓ ≤ n * a) :
    ∀ᶠ P in atTop, window D ℓ P S ≤ n * c := by
  classical
  induction n generalizing ℓ with
  | zero =>
    refine .of_forall fun P => ?_
    rw [window_apply, Finset.eq_empty_of_forall_notMem (s := primesIn ℓ P) fun p m => by have := mem_primesIn.1 m; simp at l; linarith [this.1, this.2]]; simp
  | succ n ih =>
    filter_upwards [ih le_rfl, (tendsto_atTop_add_const_right _ (n * a) tendsto_id).eventually h] with P x y
    rw [Nat.cast_succ, add_one_mul] at l ⊢
    refine le_trans ?_ (add_le_add x y)
    rw [window_apply, window_apply, window_apply, ← Finset.sum_union_inter]
    exact le_add_right (Finset.sum_le_sum_of_subset fun p => by simp only [Finset.mem_union, mem_primesIn, Set.mem_Ico, id]; grind)

theorem crosses_length (h : θ.Crosses A) (ℓ) {ε : ℝ} (e : 0 < ε) : ∃ h > 0, ∀ z, ∀ᶠ P in atTop,
    window D ℓ P {x ∈ θ.given | ε / 2 < thickDist D x (h * Y.exp z) (A z) (A (z * (θ.cls x)⁻¹))} ≤ .ofReal ε := by
  obtain ⟨n, l⟩ := exists_nat_ge (ℓ / θ.length)
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt e (n + 2)
  have : 0 ≤ n * η := by positivity
  refine (h η p).imp fun t k => ⟨k.1, fun z => (window_length (k.2 z) n ((div_le_iff₀ θ.zero_lt_length).1 l)).mono fun P w => ?_⟩
  refine le_trans (measure_mono ?_) (w.trans ?_)
  · exact fun x m => ⟨m.1, by linarith [m.2]⟩
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' p.le]; exact ENNReal.ofReal_le_ofReal (by linarith)

theorem uniform (f : Y →ₜ* Z) : UniformContinuous f := uniformContinuous_of_continuousAt_one f (map_continuous f).continuousAt

theorem isCode_comp {θ' : Classes D Z} {A : Z → L.Sub ι} (h : θ'.IsCode A) (f : Y →ₜ* Z) (pos : ∀ c, Z.pos (f c) = Y.pos c)
    (near : ∀ ε > 0, ∀ᶠ x in most D, x ∈ θ.given → x ∈ θ'.given ∧ dist (f (θ.cls x)) (θ'.cls x) < ε) : θ.IsCode fun c => A (f c) := by
  have ex c : Z.exp (f c) = Y.exp c := congrArg Real.exp (pos c)
  refine ⟨h.uniformContinuous.comp (uniform f), fun ε e => (h.cheap ε e).imp fun C k c => ex c ▸ k _, fun ε e => ?_⟩
  obtain ⟨δ, d, u⟩ := Metric.uniformContinuous_iff.1 h.uniformContinuous _ (half_pos e)
  refine (crosses_length h.crosses θ.length (half_pos e)).imp fun t k => ⟨k.1, fun c => ?_⟩
  filter_upwards [k.2 (f c), (most_iff.2 (near δ d) θ.length).eventually_le_const (ENNReal.ofReal_pos.2 (half_pos e))] with P a b
  refine le_trans (measure_mono ?_) ((measure_union_le ..).trans ((add_le_add a b).trans (by rw [← ENNReal.ofReal_add, add_halves] <;> positivity)))
  refine fun x ⟨g, l⟩ => or_not_of_imp fun n => ⟨(n g).1, ?_⟩
  have := @u (f c * (f (θ.cls x))⁻¹) (f c * (θ'.cls x)⁻¹) (by simpa using (n g).2)
  replace l := l.trans_le (locDist_le_add _ _ _ _ (A (f c)) (A (f c * (θ'.cls x)⁻¹)))
  simp only [map_mul, map_inv, dist_self, thickDist, ex] at l ⊢
  linarith

theorem isCode_limit (h : ∀ ε > 0, ∃ B, θ.IsCode B ∧ ∀ c, dist (A c) (B c) < ε) : θ.IsCode A := by
  refine ⟨uniformContinuous_of_uniform_approx_of_uniformContinuous fun u m => ?_, fun ε e => ?_, fun ε e => ?_⟩
  · obtain ⟨ε, e, k⟩ := Metric.mem_uniformity_dist.1 m
    exact (h ε e).imp fun B b => ⟨b.1.uniformContinuous, fun c => k (b.2 c)⟩
  all_goals obtain ⟨B, b, d⟩ := h (ε / 4) (by positivity)
  · exact (b.cheap _ (half_pos e)).imp fun C k c => (k c).imp fun X x => ⟨x.1, by linarith [x.2.1, d c, dist_triangle_right X (A c) (B c)], x.2.2⟩
  refine (crosses_length b.crosses θ.length e).imp fun t k => ⟨k.1, fun c => (k.2 c).mono fun P => le_trans (measure_mono fun x ⟨g, l⟩ => ⟨g, ?_⟩)⟩
  unfold thickDist
  linarith [l.trans_le (locDist_le_add _ _ _ _ (B c) (B (c * (θ.cls x)⁻¹))), d c, d (c * (θ.cls x)⁻¹)]

variable (θ) in
def Spread : Prop := ∀ ⦃Q : PrimePlace L → Prop⦄, (∀ᶠ x in most D, Q x) → ∀ r > 0, ∀ᶠ z in comap Y.pos atTop, ∃ x ∈ θ.given, Q x ∧ dist (θ.cls x) z < r

theorem Spread.exists_acts (s : Spread θ) (h : θ.IsCode A) : ∃ ρ : Acts Y (fieldOf A), (∀ u c, ρ u (A c) = A (c * u)) ∧
    ∀ {κ : Type} [Finite κ] {B : L.Sub κ}, fieldOf A B → θ.IsCode (ρ · B) := by
  obtain ⟨Z, i, ρ, θ', inj, pos, -, act, given, -, near, code⟩ := CodeSymmetries.out θ h
  have closed := (isProperMap_of_comp_of_t2 (map_continuous i) Y.continuous_pos ((funext pos : Y.pos ∘ i = _) ▸ Z.isProperMap_pos)).isClosedMap
  have onto : Function.Surjective i := fun c => closed.isClosed_range.closure_subset <| Metric.mem_closure_range_iff.2 fun ε e => by
    have far : Tendsto (fun t => c * i (Z.real t)) atTop (comap Y.pos atTop) :=
      tendsto_comap_iff.2 (by simpa [Function.comp_def, pos] using tendsto_atTop_add_const_left _ (Y.pos c) tendsto_id)
    obtain ⟨t, x, g, q, d⟩ := (far.eventually (s (most_iff.1 (near _ (half_pos e))) _ (half_pos e))).exists
    refine ⟨θ'.cls x * (Z.real t)⁻¹, ?_⟩
    rw [← dist_mul_right _ _ (i (Z.real t)), ← map_mul, inv_mul_cancel_right, dist_comm]
    exact (dist_triangle _ (θ.cls x) _).trans_lt (by linarith [q g])
  let e := MulEquiv.ofBijective i ⟨inj, onto⟩
  let j : Y →ₜ* Z := ⟨e.symm, (IsClosedEmbedding.of_continuous_injective_isClosedMap (map_continuous i) inj closed).continuous_iff.2
    (continuous_id.congr fun c => (e.apply_symm_apply c).symm)⟩
  have ij c : i (j c) = c := e.apply_symm_apply c
  refine ⟨ρ.comp j, by simp [act, ij], fun m => isCode_comp (code _ _ m) j (fun c => by rw [← pos, ij]) fun ε p => ?_⟩
  obtain ⟨δ, d, u⟩ := Metric.uniformContinuous_iff.1 (uniform j) ε p
  refine (most_iff.1 (near _ (half_pos d))).mono fun x n g => ⟨given ▸ g, ?_⟩
  simpa only [inj (ij _), dist_comm] using u ((n g).trans_lt (half_lt_self d))

variable (θ) in
structure AnyCode where
  {ι : Type}
  [finite : Finite ι]
  {A : Y → L.Sub ι}
  code : θ.IsCode A

attribute [instance] AnyCode.finite

variable (θ) in
def classField : SubField L := ⨆ C : AnyCode θ, fieldOf C.A

theorem fieldOf_le_classField (h : θ.IsCode A) : fieldOf A ≤ classField θ := le_iSup (fun C : AnyCode θ => fieldOf C.A) ⟨h⟩

theorem code_mem (h : θ.IsCode A) (c) : classField θ (A c) := fieldOf_le_classField h (fieldOf_self A c)

theorem directed_codes : Directed (· ≤ ·) fun C : AnyCode θ => fieldOf C.A := fun C E => ⟨⟨C.code.sum E.code⟩, sup_le_iff.1 (fieldOf_prod ..).ge⟩

variable {Θ : Integers.Theta L} {θ : Classes Θ.primes Y} {X : L.Sub ι}

instance : Nonempty (AnyCode θ) := ⟨⟨θ.isCode_theta⟩⟩

theorem le_classField : Θ.field ≤ classField θ :=
  fieldOf_le.2 ⟨(constants_le_fieldOf _).trans (fieldOf_le_classField θ.isCode_theta), fun t => by simpa using code_mem θ.isCode_theta (Y.real t)⟩

namespace Spread
variable (s : Spread θ)
include s

theorem exists_all : ∃ ρ : Acts Y (classField θ), ∀ (C : AnyCode θ) u c, ρ u (C.A c) = C.A (c * u) := by
  choose ρ act _ using fun C : AnyCode θ => s.exists_acts C.code
  choose τ e using fun u => PartialFieldEmb.exists_iSup (fun C => ρ C u) fun C E => by
    let S : AnyCode θ := ⟨C.code.sum E.code⟩
    obtain ⟨a, b⟩ : fieldOf C.A ≤ fieldOf S.A ∧ fieldOf E.A ≤ fieldOf S.A := sup_le_iff.1 (fieldOf_prod ..).ge
    have k c := prod_eq_prod.1 (((ρ S u).map_prod (a (fieldOf_self _ c)) (b (fieldOf_self _ c))).symm.trans (act S u c))
    have le (C : AnyCode θ) (l : fieldOf C.A ≤ fieldOf S.A) (k : ∀ c, ρ S u (C.A c) = C.A (c * u)) : fieldOf C.A ≤ (ρ S u).equalizer (ρ C u) :=
      fun _ _ X m => PartialFieldEmb.equalizer_apply.2 ⟨⟨l m, m⟩, fieldOf_ext _ _ l le_rfl (fun n => by rw [Acts.const _ _ n, Acts.const _ _ n]) (fun c => by rw [k, act]) m⟩
    exact ⟨S, le C a fun c => (k c).1, le E b fun c => (k c).2⟩
  have tr (C : AnyCode θ) u c : τ u (C.A c) = C.A (c * u) := (e u C (fieldOf_self _ c)).trans (act ..)
  have ind {M : SubField L} (h : ∀ (C : AnyCode θ) (κ : Type) [Finite κ] (X : L.Sub κ), fieldOf C.A X → classField θ X → M X) : classField θ ≤ M :=
    iSup_le fun C κ _ X m => h C κ X m (fieldOf_le_classField C.code m)
  have mem u : classField θ ≤ into (τ u) (classField θ) := ind fun C _ _ X m w => into_apply.2 ⟨w, e u C m ▸ fieldOf_le_classField C.code ((ρ C).mem u m)⟩
  refine ⟨⟨τ, Θ.constants_le.trans le_classField, fun u _ m => (mem u m).2, fun m => ?_, fun u w _ m => ?_, fun m => ?_,
    fun u _ n => (e u ⟨θ.isCode_theta⟩ (constants_le_fieldOf _ n)).trans (Acts.const _ _ n)⟩, tr⟩
  · exact (ind (M := agree (τ 1) (.refl ⊤)) (fun C _ _ X m w => ⟨⟨w, trivial⟩, (e 1 C m).trans (Acts.one_apply _ m)⟩) m).2
  · refine (ind (M := agree (τ (u * w)) ((τ w).comp (τ u) fun _ _ _ m => (mem u m).2)) (fun C _ _ X m k => agree_apply.2 ⟨⟨k, k⟩, ?_⟩) m).2
    change _ = τ w (τ u X)
    rw [e _ C m, e _ C m, e _ C (Acts.mem _ _ m), Acts.mul_apply _ _ _ m]
  · exact (PartialFieldEmb.continuity_apply.1 (ind (M := PartialFieldEmb.continuity τ) (fun C _ _ X m w =>
      PartialFieldEmb.continuity_apply.2 ⟨w, ((ρ C).continuous m).congr fun u => (e u C m).symm⟩) m)).2

def act : Acts Y (classField θ) := s.exists_all.choose

theorem act_code (h : θ.IsCode A) (u c) : s.act u (A c) = A (c * u) := s.exists_all.choose_spec ⟨h⟩ u c

theorem act_theta (u t) : s.act u (Θ.A t) = Θ.A (t + Y.pos u) := by simpa using s.act_code θ.isCode_theta u (Y.real t)

theorem act_mem (h : θ.IsCode A) (u) {κ : Type} [Finite κ] {X : L.Sub κ} (m : fieldOf A X) : fieldOf A (s.act u X) :=
  (fieldOf_le (F := into (s.act u) (fieldOf A)) |>.2 ⟨fun _ _ X n => by simp [s.act.const u n, s.act.constants_le n, constants_le_fieldOf A n],
    by simp [code_mem h, s.act_code h]⟩ m).2

theorem isCode_act (m : classField θ X) : θ.IsCode (s.act · X) := isCode_limit fun ε e => by
  obtain ⟨C, B, b, d⟩ := (SubField.iSup_directed directed_codes).1 m ε e
  obtain ⟨ρ, act, code⟩ := s.exists_acts C.code
  have l := fieldOf_le_classField C.code
  refine ⟨_, code b, fun u => ?_⟩
  rwa [fieldOf_ext (ρ u) (s.act u) le_rfl l (fun n => by rw [Acts.const _ _ n, Acts.const _ _ n]) (fun c => by rw [act, s.act_code C.code]) b,
    (s.act u).dist_eq m (l b)]

theorem isCode_iff : θ.IsCode A ↔ ∃ X, classField θ X ∧ A = (s.act · X) :=
  ⟨fun h => ⟨_, code_mem h 1, by simp [s.act_code h]⟩, fun ⟨_, m, e⟩ => e ▸ s.isCode_act m⟩

end Spread
end Maass.Legs.ReciprocityClassField.ClassField
