import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Restriction.Supermodularity
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Lattice
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.NeutralLimit
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.PieceSections

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Cutting
open Filter Topology Rules Lin.Sub Function Scale
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {W : Stages c U I} {M : Master W} {𝒰 : Ultrafilter I} {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N] {A : ℝ}

variable (M 𝒰) in
structure Setting (N : Submodule ℝ c.spectrum.N) (A : ℝ) where
  a : ℝ
  v : U
  B : ℝ≥0∞
  flat : W.IsFlat 𝒰 B
  rounds : W.Rounds 𝒰 M.round
  pos : 0 < A
  nonneg : 0 ≤ a
  le : a ≤ A

namespace Setting
variable (C : Setting M 𝒰 N A)

structure Good (i : M.Index I) : Prop where
  small : (M.grid i.2.2).ε ≤ 1
  moderate (j) : (W i.1 j).Moderate
  narrows (j) {a} : 0 ≤ a → a ≤ C.a → (M.spot i j).Narrows (M.first A i j) ((M.spot i j).width a)

abbrev Index : Type := Subtype C.Good
def filter : Filter C.Index := comap Subtype.val (M.ultra 𝒰 : Filter (M.Index I))
abbrev Family (ι : Type) : Type := ∀ i : C.Index, (W i.1.1).J → L.Sub ι

variable (M A) in
def degree (γ : M.Γ) : ℝ := ((M.grid γ).even A).card * (M.grid γ).ε

include C in
theorem degree_mem (γ) : degree M A γ ∈ Set.Icc A (A + (M.grid γ).ε) := by
  have p := (M.good γ).pos
  rw [degree, Grid.even, Finset.card_image_of_injective _ (mul_right_injective₀ two_ne_zero), Finset.card_range]
  exact ⟨(div_le_iff₀ p).1 (Nat.le_ceil _), (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_pos C.pos p).le).le p.le).trans_eq (by field_simp)⟩

include C in
theorem tendsto_degree : Tendsto (degree M A) M.𝒱 (𝓝 A) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
  (by simpa using (Grid.tendsto_ε.comp M.thin).const_add A) (fun γ => (C.degree_mem γ).1) fun γ => (C.degree_mem γ).2

instance : C.filter.NeBot := by
  refine NeBot.comap_of_range_mem inferInstance (Subtype.range_coe_subtype ▸ M.eventually (C.flat.moderate.mono fun n mod => ?_))
  let u (j) := (W n j).vars.ν ((W n j).vars.lift ((W n j).probe M.x)) - (W n j).form M.x
  filter_upwards [eventually_all.2 fun j => (M.order.eventually_gt_atTop (A + 1 - u j)).and (M.wide.eventually_ge_atTop (C.a + u j))] with m h
  filter_upwards [(Grid.tendsto_ε.comp M.thin).eventually_le_const one_pos] with γ (small : (M.grid γ).ε ≤ 1)
  refine ⟨small, mod, fun j a l l' => ?_⟩
  have ⟨_, _⟩ := h j
  have : (M.spot (n, m, γ) j).width a = a + u j + (M.pole m).order := by simp only [Spot.width, u]; ring
  exact ⟨by change (M.grid γ).ε < _; linarith [C.pos], (C.degree_mem γ).2.trans_lt (by linarith), by change _ ≤ M.w m; linarith,
    fun k m => by obtain ⟨l, -, e⟩ := Finset.mem_image.1 m; omega⟩

abbrev spot (a : ℝ) (i : C.Index) (j : (W i.1.1).J) : Spot c U := M.exactSpot (M.first A) a i.1 j
abbrev piece (a : ℝ) (i : C.Index) (j : (W i.1.1).J) : Piece c (U × N) := (C.spot a i j).piece N ((M.round i.1.1 j).kappaMap M.x) (M.first A i.1 j)

def scale : Scale fun i : C.Index => (W i.1.1).J :=
  ⟨fun i => (M.stages N (M.first A) i.1).weight, fun i j => (C.piece C.a i j).shift (C.v, 0), fun i => (M.stages N (M.first A) i.1).nonneg⟩

theorem tendsto_val : Tendsto Subtype.val C.filter (M.ultra 𝒰 : Filter (M.Index I)) := tendsto_comap

theorem small_of {f : ∀ i : C.Index, (W i.1.1).J → ℝ} {r : ℝ} (h : ∀ ε > 0, ∀ᶠ n in 𝒰, ∃ g, (W n).sum g ≤ r + ε ∧
    ∀ j, ∀ η > 0, ∀ᶠ m in atTop, ∀ᶠ γ in M.𝒱, ∀ k : C.Good (n, m, γ), 2 * (M.F m).width * f ⟨_, k⟩ j ≤ g j + η) :
    Small C.filter fun i => C.scale.sum i (f i) - r / A := by
  intro ε p
  have pos := C.pos
  have q : 0 < ε * A / 3 := by positivity
  refine eventually_comap.2 (M.eventually ((h _ q).mono fun n ⟨g, total, h⟩ => ?_))
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt q ((W n).sum fun _ => 1)
  filter_upwards [eventually_all.2 fun j => h j η hη] with m h
  filter_upwards [eventually_all.2 h, (C.tendsto_degree.mul_const (ε + r / A)).eventually_const_le (u := r + 2 * (ε * A / 3))
    (by rw [mul_add, mul_div_cancel₀ _ pos.ne']; linarith)] with γ h near
  rintro ⟨_, k⟩ rfl
  have d := pos.trans_le (C.degree_mem γ).1
  have e : degree M A γ * C.scale.sum ⟨_, k⟩ (f ⟨_, k⟩) = (W n).sum fun j => 2 * (M.F m).width * f ⟨_, k⟩ j := by
    refine (Finset.mul_sum ..).trans (Finset.sum_congr rfl fun j _ => ?_)
    change _ * ((W n).weight j * (2 * (M.F m).width / degree M A γ) * _) = _
    field_simp
  have l := (W n).sum_le fun j => h j k
  rw [Stage.sum_add] at l; rw [← Stage.sum_mul_const, one_mul] at small
  exact sub_le_iff_le_add.2 (le_of_mul_le_mul_left (by linarith) d)

structure Slice where
  ξ : Z → ℝ
  φ : N
  a : ℝ
  divisor : c.spectrum.Divisor ξ
  classOf : c.spectrum.classOf ξ = φ
  width : a + mass ξ = C.a
  nonneg : 0 ≤ a

@[reducible] def start : C.Slice := ⟨0, 0, C.a, .zero, by simp, by simp [mass], C.nonneg⟩

namespace Slice
variable {C} (t : C.Slice) {X Y : W.Family ι}

theorem le : t.a ≤ C.a := by linarith [t.width, t.divisor.profile.mass_nonneg]
theorem w_eq (i j) : (C.spot t.a i j).w = (C.spot t.a i j).width t.a := (i.2.narrows j t.nonneg t.le).exactWidth_eq

theorem w_add (i j) : (C.spot t.a i j).w + mass t.ξ = (C.spot C.a i j).w := by
  rw [t.w_eq, C.start.w_eq]; simp only [Spot.width, Spot.D]; linarith [t.width]

abbrev stages := M.exact N (M.first A) t.a

def emb (i j) : PartialRankEmbedding (C.spot t.a i j).vars.Mov L := (C.spot t.a i j).vars.ev ((C.spot C.a i j).twist t.ξ ((M.round i.1.1 j).kappaMap M.x) (C.v, (0 : N)))

def ev (S : t.stages.Family ι) : C.Family ι := fun i j => t.emb i j (S i.1 j)

def K : C.Family ι := fun i j => ((C.spot C.a i j).kernel t.ξ ((M.round i.1.1 j).kappaMap M.x) (C.v, (0 : N))).pow ι

def H (X : W.Family ι) : C.Family ι := t.ev fun i j => (M.exactSpot (M.first A) t.a i j).sec (X i.1 j)

abbrev P (X : W.Family ι) : C.Family ι := t.ev (M.exactΦ (M.first A) t.a X)

theorem inside (i j) : (C.piece t.a i j).Inside (C.v, t.φ) (C.piece C.a i j) (C.v, 0) ((C.spot C.a i j).kernel t.ξ ((M.round i.1.1 j).kappaMap M.x) (C.v, (0 : N)))
    (comass t.ξ) (t.emb i j) := Spot.inside (σ := C.spot C.a i j) _ t.divisor (t.w_add i j) rfl (by simp [t.classOf])

theorem has (h : W.Has X) (i j) : (C.spot t.a i j).Has (X i.1.1 j) := (M.has_spot h i.1 j).narrow

theorem H_self (i j) (X : L.Sub ι) : (C.spot t.a i j).H t.a X = (C.spot t.a i j).sec X := by simp only [Spot.H, Spot.van_eq_top (t.w_eq i j), pow_top, inf_top_eq]

theorem sh_sec (h : W.Fin X) (i j) : (C.spot t.a i j).vars.SubsheafClass ((C.spot t.a i j).sec (X i.1.1 j)) := by
  simpa only [t.H_self] using (t.has h.1 i j).sh_H (h.fin ..) t.a

theorem H_eq (h : W.Fin X) (i j) : t.H X i j = (C.piece C.a i j).ev (C.v, 0) ((C.spot C.a i j).sec (X i.1.1 j)) ⊓ t.K i j :=
  Spot.ev_twist_sec (σ := C.spot C.a i j) (Vars.lifts ..).fits t.divisor.smooth (t.w_add i j) (C.start.has h.1 i j) (h.fin ..)

theorem P_eq (h : W.Has X) (i j) : t.P X i j = (C.piece C.a i j).ev (C.v, 0) (M.exactΦ (M.first A) C.a X i.1 j) ⊓ t.K i j :=
  Spot.ev_twist_Φ (σ := C.spot C.a i j) (Vars.lifts ..).fits t.divisor.smooth (t.w_add i j) (C.start.has h i j)

theorem base (C : Setting M 𝒰 N A) (i j) : c.spectrum.Divisor ((C.spot C.a i j).vars.lift ((C.piece C.a i j).probe (C.v, 0)) (M.F i.1.2.1)) :=
  (Vars.lifts ..).divisor (Finset.mem_insert_self ..)

theorem bundles_K : Bundles (t.K : C.Family ι) := fun i j => Bdl.pow (Axis.bundle_kernel _ ((base C i j).add t.divisor).smooth)

theorem K_anti {t t' : C.Slice} (l : t.ξ ≤ t'.ξ) : (t'.K : C.Family ι) ≤ t.K := fun i j =>
  pow_mono (Axis.K_anti _ ((base C i j).add t.divisor).profile ((base C i j).add t'.divisor).profile (add_le_add le_rfl l))

theorem H_inf (h : W.Fin X) : C.start.H X ⊓ t.K = t.H X := by
  funext i j; simp only [Pi.inf_apply, H_eq _ h, inf_assoc, inf_of_le_right (K_anti (ι := ι) (t := C.start) t.divisor.nonneg i j)]

theorem P_inf (h : W.Has X) : C.start.P X ⊓ t.K = t.P X := by
  funext i j; simp only [Pi.inf_apply, P_eq _ h, inf_assoc, inf_of_le_right (K_anti (ι := ι) (t := C.start) t.divisor.nonneg i j)]

theorem ev_Ψ (h : W.Fin X) : t.ev (M.exactΨ (M.first A) t.a X) = t.H X ⊓ t.P W.top ⊔ t.P W.bot :=
  funext₂ fun i j => Spot.map_Ψ _ (t.w_eq i j) (t.has h.1 i j) (h.fin ..)

theorem H_mono (h : W.Fin X) (h' : W.Fin Y) (l : X ≤ Y) : t.H X ≤ t.H Y := fun i j =>
  PHom.mono _ (Vars.moving_of_subsheaf (t.sh_sec h i j)) (Vars.moving_of_subsheaf (t.sh_sec h' i j)) (by simpa only [t.H_self] using (t.has h.1 i j).H_mono (t.has h'.1 i j) (l _ j) t.a)

variable {S S' : t.stages.Family ι}

theorem bundles (h : t.stages.Fin S) : Bundles (t.ev S) := fun i j => ((t.inside i j).subq (h.piece i.1 j) (h.piece i.1 j) le_rfl).1
theorem ev_mono (h : t.stages.Has S) (h' : t.stages.Has S') (l : S ≤ S') : t.ev S ≤ t.ev S' := fun i j => PHom.mono _ (h.has i.1 j).moving_of_has (h'.has i.1 j).moving_of_has (l _ j)

theorem scale_excess_ev_eq (h : t.stages.Has S) (h' : t.stages.Has S') (i) : C.scale.exc (t.ev S) (t.ev S') i = (t.stages i.1).exc (S i.1) (S' i.1) :=
  (t.stages i.1).sum_congr fun j => PartialRankEmbedding.exc_apply_apply _ (h.has i.1 j).moving_of_has (h'.has i.1 j).moving_of_has

theorem h0_eq (h : t.stages.Fin S) (h' : t.stages.Fin S') (l : S ≤ S') (b i) :
    C.scale.h0 (t.ev S) (t.ev S') b i = (t.stages i.1).h0 (C.v, t.φ) (S i.1) (S' i.1) (b - comass t.ξ) :=
  (t.stages i.1).sum_congr fun j => (((t.inside i j).h0_eq (h.piece i.1 j) (h'.piece i.1 j) (l _ j) _).trans (congrArg _ (add_add_sub_cancel ..))).symm

theorem h1_eq (h : t.stages.Fin S) (h' : t.stages.Fin S') (l : S ≤ S') (b i) :
    C.scale.h1 (t.ev S) (t.ev S') b i = (t.stages i.1).h1 (C.v, t.φ) (S i.1) (S' i.1) (b - comass t.ξ) :=
  (t.stages i.1).sum_congr fun j => (((t.inside i j).h1_eq (h.piece i.1 j) (h'.piece i.1 j) (l _ j) _).trans (congrArg _ (add_add_sub_cancel ..))).symm

theorem slopes {i j} {E E' : L.Sub ι} (q : (C.spot t.a i j).vars.IsFiniteDegreeSubquotient (update ((W i.1.1 j).probe C.v) (M.F i.1.2.1) (t.φ - (M.round i.1.1 j).kappa M.x C.v)) E E') :
    let p := update ((W i.1.1 j).probe C.v) (M.F i.1.2.1) (t.φ - (M.round i.1.1 j).kappa M.x C.v)
    IsSubbundlePair (t.emb i j E) (t.emb i j E') ∧ ∀ b,
      h0 (t.emb i j E) (t.emb i j E') (C.scale.shift i j + b) = (C.spot t.a i j).vars.h0 p E E' (b - comass t.ξ - (W i.1.1 j).form C.v) ∧
      h1 (t.emb i j E) (t.emb i j E') (C.scale.shift i j + b) = (C.spot t.a i j).vars.h1 p E E' (b - comass t.ξ - (W i.1.1 j).form C.v) := by
  intro p
  have d := (C.spot C.a i j).vars.lifts ((C.piece C.a i j).probe (C.v, 0))
  have f := Spot.fits_twist (σ := C.spot C.a i j) (l := (C.spot t.a i j).lt_w) (l' := (C.spot t.a i j).w_lt) d.fits t.divisor.smooth (t.w_add i j)
  have k : (C.spot t.a i j).vars.Lifts p ((C.spot C.a i j).twist t.ξ ((M.round i.1.1 j).kappaMap M.x) (C.v, (0 : N))) := by
    refine ⟨fun {G} m => ?_, fun {G} m => ?_, f.lt⟩ <;> obtain rfl | ne := eq_or_ne G (M.F i.1.2.1)
    · simpa only [Spot.twist, update_self] using (base C i j).add t.divisor
    · simpa only [Spot.twist, update_of_ne ne] using d.divisor m
    · rw [Spot.twist, update_self, c.spectrum.classOf_add (base C i j).fin t.divisor.fin, d.classOf m]
      simp [p, Spot.testMap_eq_update, t.classOf, neg_add_eq_sub]
    · rw [Spot.twist, update_of_ne ne, d.classOf m]; simp [p, Spot.testMap_eq_update, ne]
  have ν (b) : b - comass t.ξ - (W i.1.1 j).form C.v + (C.spot t.a i j).vars.ν ((C.spot C.a i j).twist t.ξ ((M.round i.1.1 j).kappaMap M.x) (C.v, (0 : N))) =
      C.scale.shift i j + b := by
    have e (a D) : (C.spot a i j).vars.ν D = comass (D (M.F i.1.2.1)) + (W i.1.1 j).vars.ν D := Finset.sum_insert (M.spot i.1 j).notMem
    have e' (D ξ) : (W i.1.1 j).vars.ν (update D (M.F i.1.2.1) ξ) = (W i.1.1 j).vars.ν D :=
      Finset.sum_congr rfl fun G m => by rw [update_of_ne (ne_of_mem_of_not_mem m (M.spot i.1 j).notMem)]
    change _ = (C.spot C.a i j).vars.ν _ - (W i.1.1 j).form C.v + b
    rw [e, e, Spot.twist, e', update_self, (base C i j).test.comass_add t.divisor.test]; ring
  exact ⟨k.isFiniteDegreeSubquotient_eval q, fun b => by rw [k.h0_eq q, k.h1_eq q, ν]; exact ⟨rfl, rfl⟩⟩

end Slice
end Setting
end GaussianFoundations.Points.Construction.Flat.Cutting
