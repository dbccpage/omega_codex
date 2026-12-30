import Gln.GaussianModel.RankTwo.Points.RandomPointsSample
import Gln.GaussianModel.RankTwo.GenericSurface.GenericValues
import Gln.GaussianModel.RankTwo.Lattices.SpaceOfLattices
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Defs
import Gln.GaussianModel.RankTwo.Foundations.TypicalSequences.Defs
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Means
import Gln.GaussianModel.RankTwo.BaseField.Windows
import Gln.GaussianModel.RankTwo.Lattices.Mertens

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter MeasureTheory
open GaussianFoundations.Motives (Qbar)

@[simps B s w α] def far (p : RayPrime) (z : G × Qbar) : Problem := .on (-p.cls) (z.1 * dil p.leg⁻¹) p.leg 1 z.2

@[simp] theorem far_sheet (p z) : (far p z).sheet = -p.cls := rfl

theorem far_eq (p : RayPrime) [h : p.Principal] (z) : far p z = ⟨z.1 * dil p.leg⁻¹, p.leg, 1, z.2⟩ := by rw [far, h.cls_eq, neg_zero]

theorem far_zero (p g) : far p (g, 0) = .ofPoint g p.leg 1 := by ext : 1 <;> simp [Leg.cls, RayPrime.cls]

def rowBasis (Λ : Lattices.Lat) (y : ℕ) : G := basis Λ * ofInt (.upper y * .fricke)

def crossing (p : RayPrime) (Λ : Lattices.Lat) (y x : ℕ) : G × Qbar := (rowBasis Λ y, intEmb p.gen / (intEmb auxMu * (y - x)))

def slopes (p : RayPrime) : Weight ℕ := (Weight.uniform (Fin (p.1 ^ p.1))).map Fin.val

instance (p : RayPrime) : (slopes p).IsMean :=
  have : Nonempty (Fin (p.1 ^ p.1)) := ⟨0, pow_pos p.2.pos _⟩
  inferInstanceAs (Weight.map _ _).IsMean

instance (p : RayPrime) : (slopes p).IsFinite := inferInstanceAs (Weight.map _ _).IsFinite

def pointLaw (p : RayPrime) : Weight (G × Qbar) :=
  ((Weight.ofMeasure (volume : Measure Lattices.Lat)).prod ((slopes p).prod (slopes p))).map fun a => crossing p a.1 a.2.1 a.2.2

instance (p : RayPrime) : (pointLaw p).IsMean := inferInstanceAs (Weight.map _ _).IsMean

section
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Rules W) {m m' : Member}

theorem _root_.RankTwoForms.Member.near_of_legs (g : m.g = m'.g) (s : m.scale 0 = m'.scale 0) (k) (l : m.leg 0 * m.leg 1 = .unit k ^ 2 * (m'.leg 0 * m'.leg 1)) (P) :
    Near 0 (m.problem P) (m'.problem P) := by
  rw [Member.problem, g]
  exact .legs k (by simp only [Leg.coe_mul, Member.coe_leg, s]) (by rw [mul_mul_mul_comm, l]; ac_rfl)

def _root_.RankTwoForms.Member.lowTurns : Set LegTurn := Metric.closedBall (0 : Fin datum.d → ℝ) 1 ×ˢ Set.Icc (0 : Cls) fun i => 2 * datum.ord i

theorem _root_.RankTwoForms.Member.isCompact_lowTurns : IsCompact Member.lowTurns := (isCompact_closedBall ..).prod (Set.finite_Icc ..).isCompact

theorem _root_.RankTwoForms.Member.exists_lowTurn (t : LegTurn) : ∃ t' ∈ Member.lowTurns, ∃ k, Leg.exp (0, t) = .unit k ^ 2 * .exp (0, t') := by
  have p i : (0 : ℤ) < 2 * datum.ord i := by have := datum.ord_pos i; omega
  refine ⟨(fun i => t.1 i - 2 * round (t.1 i / 2), fun i => t.2 i % (2 * datum.ord i)),
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => abs_le.2 ?_), fun i => Int.emod_nonneg _ (p i).ne',
      fun i => (Int.emod_lt_of_pos _ (p i)).le⟩, (fun i => round (t.1 i / 2), fun i => t.2 i / (2 * datum.ord i)), ?_⟩
  · constructor <;> linarith [abs_le.1 (abs_sub_round (t.1 i / 2))]
  · ext <;> simp [Leg.unit, Int.emod_def, mul_assoc]

theorem _root_.RankTwoForms.Member.exists_turn_le (t : LegTurn) : ∃ t' ∈ Member.lowTurns, ∀ (m : Member) P, Near 0 ((m.turn t).problem P) ((m.turn t').problem P) :=
  let ⟨t', l, k, e⟩ := Member.exists_lowTurn t
  ⟨t', l, fun m => Member.near_of_legs rfl (by simp) k (by simp only [Member.turn_leg_zero, Member.turn_leg_one, e]; ac_rfl)⟩

theorem _root_.RankTwoForms.Member.exists_turn (g : m.g = m'.g) (s : m.scale = m'.scale) : ∃ t, ∀ P, Near 0 (m.problem P) ((m'.turn t).problem P) := by
  have e i : (m.leg i).log.1 = (m'.leg i).log.1 := Real.exp_injective (congrFun s i)
  refine ⟨(m.leg 0 * m.leg 1 / (m'.leg 0 * m'.leg 1)).log.2, Member.near_of_legs (by simpa) (by simp [s]) 0 ?_⟩
  ext <;> simp [Leg.unit, e] <;> ring

end

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] (W : AllFields τ L)

structure Far where
  I : Type
  𝒰 : Ultrafilter I
  p : I → RayPrime
  v : I → L.Place
  tendsto : Tendsto (fun i => (p i : ℕ)) 𝒰 atTop
  limit : ValuedLimit 𝒰 (fun _ => L) fun i => testAt (power W (p i) 1) (v i)

theorem exists_firstWindow : ∃ T ≥ 0, ∀ t ≥ T, (primesIn 1 t).Nonempty := by
  obtain ⟨T, h⟩ := RayPrime.exists_near one_half_pos
  refine ⟨max T 0, le_max_right .., fun t l => (h (t + 1 / 2, 0) (by dsimp; linarith [le_max_left T 0])).imp fun p d => ?_⟩
  have : |Real.log p - (t + 1 / 2)| < 1 / 2 := (le_max_left ..).trans_lt d
  exact mem_primesIn.2 ⟨by linarith [abs_lt.1 this], by linarith [abs_lt.1 this]⟩

def firstWindow : ℝ := exists_firstWindow.choose

theorem firstWindow_nonneg : 0 ≤ firstWindow := exists_firstWindow.choose_spec.1

theorem primesIn_nonempty {t : ℝ} (h : firstWindow ≤ t) : (primesIn 1 t).Nonempty := exists_firstWindow.choose_spec.2 t h

def primeLaw (t : ℝ) : Measure (PrimePlace L) := ProbabilityTheory.cond (window W.primes 1 (max t firstWindow)) .univ

instance (t : ℝ) : IsProbabilityMeasure (primeLaw W t) := ProbabilityTheory.cond_isProbabilityMeasure <| by
  obtain ⟨p, m⟩ := primesIn_nonempty (le_max_right t _)
  rw [window_apply, Ne, Finset.sum_eq_zero_iff]
  exact fun h => (weight_pos p).not_ge (by simpa using h p m)

def typicalFar : Filter (Far W) where
  sets := {S | ∀ ε > (0 : ENNReal), ∃ B, (∀ᶠ t in atTop, primeLaw W t B ≤ ε) ∧ ∀ F : Far W, (∀ᶠ i in F.𝒰, (F.p i, F.v i) ∉ B) → F ∈ S}
  univ_sets _ _ := ⟨∅, by simp⟩
  sets_of_superset h s ε p := (h ε p).imp fun _ h => ⟨h.1, fun F m => s (h.2 F m)⟩
  inter_sets h k ε p := by
    obtain ⟨⟨B, b, h⟩, C, c, k⟩ := And.intro (h _ (ENNReal.half_pos p.ne')) (k _ (ENNReal.half_pos p.ne'))
    refine ⟨B ∪ C, ?_, fun F m => ⟨h F (m.mono fun _ n b => n (.inl b)), k F (m.mono fun _ n c => n (.inr c))⟩⟩
    filter_upwards [b, c] with t b c using (measure_union_le _ _).trans ((add_le_add b c).trans_eq (ENNReal.add_halves ε))

namespace Far
variable {W} (F : Far W)

instance : Unbounded (F.𝒰 : Filter F.I) := ⟨_, F.tendsto⟩

class Principal : Prop where
  out (i) : (F.p i).Principal

attribute [instance] Principal.out

abbrev K : Lin := F.limit.K

abbrev Pt : Type := F.I → G × Qbar

abbrev lattice : Weight (F.I → Lattices.Lat) := .loeb F.𝒰 fun _ => volume

abbrev slope : Weight (F.I → ℕ) := .ulim F.𝒰 fun i => slopes (F.p i)

abbrev point (Λ : F.I → Lattices.Lat) (y x : F.I → ℕ) : F.Pt := fun i => crossing (F.p i) (Λ i) (y i) (x i)

def w : Weight F.Pt := (F.lattice.prod (F.slope.prod F.slope)).map fun a => F.point a.1 a.2.1 a.2.2

theorem w_apply (Φ) : F.w Φ = F.lattice fun Λ => F.slope fun y => F.slope fun x => Φ (F.point Λ y x) := rfl

instance : F.w.IsMean := inferInstanceAs (Weight.map _ _).IsMean

theorem isLimit_w : Weight.IsLimit F.𝒰 (fun i => pointLaw (F.p i)) F.w :=
  have h := Weight.isLimit_ultralimit F.𝒰 fun i => slopes (F.p i)
  (Weight.isLimit_ultralimit F.𝒰 fun _ => .ofMeasure volume).map₂ (h.map₂ h fun _ => Prod.mk) fun i Λ a => crossing (F.p i) Λ a.1 a.2

def plane (z : F.Pt) : Lattices.Lat := limUnder F.𝒰 fun i => ((z i).1 : Lattices.Lat)

variable (Y : Rules W)

def member (P : F.I → Problem) (m : Member) : F.K.Sub Unit := F.limit.lim fun i => Y.member (P i) m

def value (z : F.Pt) : Member → F.K.Sub Unit := F.member Y fun i => far (F.p i) (z i)

instance {I : Type} (P : I → Problem) (m : Member) : HasLim fun i => Y.member (P i) m := .of_on Y.countable fun _ => Y.on _

theorem on_member (P m) : On Y.sites (F.member Y P m) := F.limit.point.on (on_ultralimit (.of_forall fun _ => Y.on _))

@[simp] theorem rk_member (P m) : rk (F.member Y P m) = 1 / 2 := by
  refine (F.limit.point.rk_eq _).trans (tendsto_nhds_unique (tendsto_rk_ultralimit ..) ?_)
  simp only [Rules.member, Y.rk_val]; exact tendsto_const_nhds

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} (R : S.Realises Y) (f : SitedFieldEmbedding S.const.lin F.K)

structure Embeds : Prop where
  base {ι : Type} [Finite ι] {X : Ω.Sub ι} : R.base X → f (S.const.toLin X) = F.limit.lim fun _ => R.emb X
  value (g m) (e : Cls := 0) : f (S.const.toLin (S.value g m e)) = F.member Y.toRules (fun i => .ofPoint g (F.p i).leg 1 e) m

abbrev sample : Sample S f := ⟨F.Pt, F.value Y.toRules, fun _ _ => R.sites_eq ▸ F.on_member .., fun _ _ => F.rk_member ..⟩

end Far
end RankTwoForms.Points
