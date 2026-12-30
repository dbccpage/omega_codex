import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.SoundFrames.SectionTerms
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.SoundFrames.HallIdeal
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Jets.ThinJets
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Cells
import Gln.GaussianModel.AllRanks.Values.Frames

noncomputable section
namespace FormsAsCovers.Blur.Sound
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology MeasureTheory FormsAsCovers.Blur.True 𝔸 Matrix
open QuaternionForms hiding red ulim Profile
open Maass (Profile)
open Curves (V)
open Grand.Variety (late od)
open Model (slow)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {K σ 𝔾 : Type} [OpField K] [Fintype σ] {d : ℕ} [NeZero d]
  (X : Polarised K σ d) (j : Op (Sht (matrices L) n) →ₒ X.F) (W : ℝ) (t : ℕ) (δ : ℝ)

structure MeasuredChart where
  T : Maass.Frame (Sht (matrices L) n) (FarGroup n) (V n)
  full : Value.Full (Sht.line _ n) W T
  α : Profile (FarGroup n)
  pos : 0 < α.mass
  wide : 2 * α.mass ≤ W
  ι : Type
  [finite : Fintype ι]
  cell : V n → ι
  measurable (i : ι) : MeasurableSet (cell ⁻¹' {i})
  ψ : ι → Profile (FarGroup n)
  near (a : V n) : (ψ (cell a) - α.about (shift a) : Profile _).mass ≤ δ * α.mass
  p : ι → X.Lim
  mem (i : ι) : p i ∈ sec X.Lim t
  kills (i : ι) : ∃ (q : Op (Sht (matrices L) n)) (u : X.Lim), T.K ((ψ i).about 0) ≤ q.ker ∧ ‖p i + u * UltraPower.diag late (j q)‖ ≤ δ * (α.mass / W)
  ν : Measure (V n)
  [prob : IsProbabilityMeasure ν]
  k : ℕ
  fits : k * α.mass ≤ W
  π : (Fin k → ι) → consts X.Lim
  weight (a : Fin k → ι) : ‖(π a).1‖ ≤ ∏ l, ν.real (cell ⁻¹' {a l})
  c : (Fin k → ι) → Fin k → consts X.Lim

attribute [instance] MeasuredChart.finite MeasuredChart.prob

def push (g : GL (Fin n) 𝔸) (ψ : Profile (FarGroup n)) : Profile (FarGroup n) := (Thin.exists_image ψ g⁻¹).choose

@[simp] theorem push_apply (g : GL (Fin n) 𝔸) (ψ u) : push g ψ (shift u) = ψ (shift (g⁻¹.1 *ᵥ u)) := (Thin.exists_image ψ g⁻¹).choose_spec.2 u

@[simp] theorem mass_push (g : GL (Fin n) 𝔸) (ψ) : (push g ψ).mass = absDet g * ψ.mass := (Thin.exists_image ψ g⁻¹).choose_spec.1.trans (by simp)

theorem about_apply (ψ : Profile (FarGroup n)) (a u : V n) : ψ.about (shift a) (shift u) = ψ (shift (u - a)) := about_shift ψ a u

variable {X j W t δ}

theorem IsHall.act {R : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] {Y : Space R} (sym : Y.Symmetric 𝔾) (g : 𝔾) (φ : R →ₒ R) (e : ∀ s, g • s = φ s)
    {s τ : R} {t w δ} (h : IsHall s τ t w δ) : IsHall (g • s) (g • τ) t w δ := by
  obtain ⟨deg, u, y, small, b, sb, b', sb', eq⟩ := h
  exact ⟨sym.sec g deg, _, sym.sec g y, by simpa [e], _, sym.sec g sb, _, sym.sec g sb', by simpa [e] using congrArg φ eq⟩

theorem IsHall.delay {s τ : X.Lim} {w : ℕ} (h : IsHall s τ t w δ) : ∀ᶠ k in slow, IsHall (R := X.Lim) (delay k s) (delay k τ) t w δ := by
  obtain ⟨deg, u, y, small, b, sb, b', sb', eq⟩ := h
  rw [← Nat.cast_add] at deg
  filter_upwards [delay_mem X deg, delay_mem X y, norm_delay u, delay_mem X sb, delay_mem X sb', delay_move τ TestsBoundedBy.odd, delay_move s TestsBoundedBy.even,
    delay_move u TestsBoundedBy.even, delay_mul (Variety.ev s) b, delay_mul (Variety.ev u) b', delay_add (Variety.ev s * b) (Variety.ev u * b')] with k deg y rank sb sb' e₁ e₂ e₃ e₄ e₅ e₆
  refine ⟨Nat.cast_add (R := ℝ) t w ▸ deg, _, y, rank.trans_le small, _, sb, _, sb', e₁.symm.trans ((congrArg _ eq).trans ?_)⟩
  rw [e₆, e₄, e₅, Variety.ev, e₂, e₃]

namespace MeasuredChart
variable (C : MeasuredChart X j W t δ)

def test : X.Lim := ∑ a, Variety.ev (C.π a).1 * od (∑ l, (C.c a l).1 * C.p (a l))

theorem column_mem (a) : ∑ l, (C.c a l).1 * C.p (a l) ∈ sec X.Lim t := sum_mem fun l _ => const_mul_mem (C.c a l).2 (C.mem _)

theorem test_mem : C.test ∈ sec X.Lim t := sum_mem fun a _ => const_mul_mem (CField.smul_const _ (C.π a).2) (copy_mem _ (C.column_mem a))

def Good (α₀ : Profile (FarGroup n)) (U B : Set (V n)) : Prop := Equation.IsThin α₀ U C.α ∧ Curves.Far B δ C.ν

theorem exists_delay : ∀ᶠ k in slow, ∃ C' : MeasuredChart X j W t δ, C'.test = delay k C.test ∧ C'.Good = C.Good := by
  choose q u ker kills using C.kills
  filter_upwards [eventually_all.2 fun i => (delay_mem X (C.mem i)).and <| (norm_delay (C.p i + u i * UltraPower.diag late (j (q i)))).and <|
      (delay_add (C.p i) (u i * UltraPower.diag late (j (q i)))).and <| (delay_mul (u i) (UltraPower.diag late (j (q i)))).and (delay_diag (j (q i))),
    delay_sum .univ fun a => Variety.ev (C.π a).1 * od (∑ l, (C.c a l).1 * C.p (a l)),
    eventually_all.2 fun a => (delay_const X (C.π a).2).and <| (norm_delay (C.π a).1).and <| (delay_mul (Variety.ev (C.π a).1) (od (∑ l, (C.c a l).1 * C.p (a l)))).and <|
      (delay_move (C.π a).1 TestsBoundedBy.even).and <| (delay_move (∑ l, (C.c a l).1 * C.p (a l)) TestsBoundedBy.odd).and (delay_sum .univ fun l => (C.c a l).1 * C.p (a l)),
    eventually_all.2 fun a => eventually_all.2 fun l => (delay_const X (C.c a l).2).and (delay_mul (C.c a l).1 (C.p (a l)))] with k p sum π c
  refine ⟨{ C with
    p := (delay k <| C.p ·), mem := (p · |>.1), π := fun a => ⟨_, (π a).1⟩, weight := fun a => (π a).2.1.trans_le (C.weight a), c := fun a l => ⟨_, (c a l).1⟩
    kills := fun i => ⟨q i, delay k (u i), ker i, by simpa only [(p i).2.2] using (p i).2.1.trans_le (kills i)⟩ }, ?_, rfl⟩
  simp only [Variety.ev, od] at π sum
  simp only [test, Variety.ev, od, sum, π, c]

variable [Group 𝔾] [A : X.Acts 𝔾] [Nonempty σ]

theorem exists_act (γ : 𝔾) {g} (lin : g ∈ linearGL n) (det : absDet g = 1) (comm : ∀ a, A.hom γ (j a) = j (Op.mapHom (Sht.act _ g).toHom a)) :
    ∃ C' : MeasuredChart X j W t δ, C'.test = Function.const ℕ γ • C.test ∧
      ∀ α₀ U B, C.Good α₀ ((g.1 *ᵥ ·) ⁻¹' U) ((g⁻¹.1 *ᵥ ·) '' B) → C'.Good α₀ U B := by
  obtain ⟨T, mem, width, -, e⟩ := Sht.exists_frame_act lin C.full.mem
  have back (u : V n) : g⁻¹.1 *ᵥ g.1 *ᵥ u = u := by rw [mulVec_mulVec, g.inv_mul, one_mulVec]
  have forth (u : V n) : g.1 *ᵥ g⁻¹.1 *ᵥ u = u := by rw [mulVec_mulVec, g.mul_inv, one_mulVec]
  have meas (g : GL (Fin n) 𝔸) : Measurable (g.1 *ᵥ · : V n → V n) := (𝔸.mulEquiv g).continuous.measurable
  have ker (ψ) : T.K ((push g ψ).about 0) = Sht.act _ g (C.T.K (ψ.about 0)) := by
    rw [← e]; congr 1; ext u; simp only [about_shift, push_apply, sub_zero, Far.ContinuousProfile.div_apply]
    exact ((max_eq_left ((ψ.about (0 : V n)).nonneg (g⁻¹.1 *ᵥ u))).trans (by rw [about_shift, sub_zero])).symm
  have sym := (X.symmetric 𝔾).1
  have hom (s : X.Lim) : Function.const ℕ γ • s = UltraPower.map late (A.hom γ) s := termwise_const (A.hom γ) s
  have prob : IsProbabilityMeasure (C.ν.map (g.1 *ᵥ ·)) := ⟨by simp [Measure.map_apply (meas g)]⟩
  refine ⟨{
    T, ι := C.ι, k := C.k, π := C.π, c := C.c, α := push g C.α, cell := (C.cell <| g⁻¹.1 *ᵥ ·), ψ := (push g <| C.ψ ·), p := (Function.const ℕ γ • C.p ·)
    ν := C.ν.map (g.1 *ᵥ ·)
    full := ⟨mem, by rw [width, det, one_mul, C.full.width], top_unique (by simpa [e, C.full.top] using T.K_le ((0 : Maass.Divisor (FarGroup n) (V n)).divisorProfile.move g).div)⟩
    pos := by simpa [det] using C.pos
    wide := by simpa [det] using C.wide
    fits := by simpa [det] using C.fits
    measurable := fun i => meas g⁻¹ (C.measurable i)
    mem := fun i => sym.sec _ (C.mem i)
    near := fun a => ?_, kills := fun i => ?_, weight := fun a => ?_ }, ?_, fun α₀ U B ⟨⟨⟨f, sim⟩, sub⟩, far⟩ => ⟨⟨⟨(𝔸.mulEquiv g⁻¹).trans f, fun u => (push_apply ..).trans (sim _)⟩, ?_⟩, prob, ?_⟩⟩
  · have (ψ : Profile (FarGroup n)) : push g ψ - (push g C.α).about (shift a) = push g (ψ - C.α.about (shift (g⁻¹.1 *ᵥ a))) :=
      Maass.Divisor.ext (shift.surjective.forall.2 fun u => by simp only [Maass.Divisor.sub_apply, about_apply, push_apply, mulVec_sub])
    simpa only [this, mass_push, det, one_mul] using C.near _
  · obtain ⟨q, u, le, small⟩ := C.kills i
    refine ⟨Op.mapHom (Sht.act _ g).toHom q, Function.const ℕ γ • u, by simpa [ker, Op.ker] using (Sht.act _ g).mono le, ?_⟩
    rwa [hom, hom, ← comm, ← UltraPower.map_diag, ← map_mul, ← map_add, OpHom.rank_map, mass_push, det, one_mul]
  · refine (C.weight a).trans_eq (Finset.prod_congr rfl fun l _ => ((map_measureReal_apply (meas g) (meas g⁻¹ (C.measurable _))).trans ?_).symm)
    simp only [Set.preimage_preimage, back]
  · have fix (c : consts X.Lim) := (hom c).symm.trans (sym.const _ c.2)
    simp only [test, hom, map_sum, map_mul, Variety.map_ev, Variety.map_oddEmbedding, fix]
  · refine (closure_minimal (t := (g⁻¹.1 *ᵥ ·) ⁻¹' tsupport (C.α ∘ shift)) (fun u m => subset_tsupport _ ((push_apply g C.α u).symm.trans_ne m))
      ((isClosed_tsupport _).preimage (𝔸.mulEquiv g⁻¹).continuous)).trans fun u m => forth u ▸ sub m
  intro S m u b
  rw [map_measureReal_apply (meas g) m, map_measureReal_apply (meas g) (measurable_add_const u m)]
  simpa only [Set.preimage_preimage, mulVec_add, forth] using far.le (meas g m) _ ⟨u, b, rfl⟩

end MeasuredChart
end FormsAsCovers.Blur.Sound
