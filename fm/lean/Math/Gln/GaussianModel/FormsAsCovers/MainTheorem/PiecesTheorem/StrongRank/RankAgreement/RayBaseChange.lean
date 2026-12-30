import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GroundModelAgreement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GroundRingPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.RoundToStrong
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RankPullback

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Generic Tests.Filtration
open Diagonal.PartialClassEmbedding (ground_mem)
local notation "Cvx" => Grand.Limit.IsConvex
variable {K P ι : Type} [OpField K] [Limit.Divisors P] {d N : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {Θ : Ray 𝕏.self H N} {a b : Deg H}

variable (Θ 𝕐) in
structure Ray.Above where
  D : Scale ℕ (𝕐.all.rich H)
  on : D.IsOn Θ.z Θ.W Θ.𝔹.h Θ.Φ Θ.β N
  test {i : ℕ} {R : Type} [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] {E : (𝕐.all.axes H).Mod R} : (D.κ i).Has (D.h i) E → Θ.D.t ((intoGround 𝕐 H).cx E) = D.t E

variable (Θ) in
theorem Ray.exists_above {t : Generic.Test (𝕐.all.axes H)} {l : ℝ} (pos : 0 < l)
    (natural : ∀ (b : ℕ) ⦃h⦄, Transport.IsAmple (𝕐.all.rich H) h → IsNatural (𝕐.all.rich H) (kind 𝕐 Θ.z (b • Θ.W)) h t)
    (test : ∀ {b : ℕ} {h} {R : Type} [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] {E : (𝕐.all.axes H).Mod R}, Transport.IsAmple (𝕐.all.rich H) h → (kind 𝕐 Θ.z (b • Θ.W)).Has h E →
      Θ.D.t ((intoGround 𝕐 H).cx E) = l * t E) : ∃ Ξ : Θ.Above 𝕐, ∀ (R : Type) [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] (E : (𝕐.all.axes H).Mod R), Ξ.D.t E = l * t E := by
  refine ⟨⟨⟨Θ.D.𝒰, Θ.D.h, fun m => kind 𝕐 Θ.z ((Θ.β * (m + 1)) • Θ.W), _, Transport.Frame.moves 𝕐 H, Θ.D.ample, fun i => ?_, fun i => (natural _ (Θ.D.ample i)).smul pos,
    fun m p => (Θ.D.norm m p).mono fun i norm R _ _ _ E c has under => ?_⟩, ⟨Θ.on.filter, Θ.on.degree, fun _ => rfl⟩, test (Θ.D.ample _)⟩, fun _ _ _ _ _ => rfl⟩
  · have k := Θ.on.kind i ▸ Θ.D.small i
    constructor <;> rintro _ rfl; exacts [let l := k.1 _ rfl; ⟨l.1, l.2⟩, k.2 _ rfl]
  have e := test (Θ.D.ample i) has
  rw [Θ.on.kind, kind_eq] at norm; rw [kind_eq] at has under
  have := norm (c := c) ((intoGround 𝕐 H).has_wideDirectImage has) fun θ m => (mul_le_mul_of_nonneg_left ((intoGround 𝕐 H).gauge_wideDirectImage_le E θ) c.2).trans (under θ m)
  rwa [e, (intoGround 𝕐 H).size_wideDirectImage] at this

variable (Θ 𝕐) in
theorem Ray.exists_axes : ∃ 𝔸, Transport.Same (𝕐.all.axes H) 𝔸 ∧ 𝔸.h = Θ.𝔹.h ∧ 𝔸.x = ((intoGround 𝕐 H).map.alg <| Θ.𝔹.x ·) :=
  have := Transport.IsAmple.same (A := 𝕏.self.all.rich H) Θ.ample.1 (by simpa only [pow_one] using Θ.zero 1)
  (Robustness.Values.exists_image (Diagonal.PartialClassEmbedding.isProper_ground 𝕐 H) Θ.𝔹 Θ.ample.1).imp fun _ => .imp_right (.imp_right funext)

variable (Θ 𝕐) in
theorem Ray.exists_axes_baseChange : ∃ 𝔸 : RamanujanBound.Axes (𝕐.all.deg H) d, 𝔸.h = Θ.𝔹.h ∧ 𝔸.x = ((intoGround 𝕐 H).map.alg <| Θ.𝔹.x ·) := (Θ.exists_axes 𝕐).imp fun _ => And.right

omit [NeZero d] in
theorem step_lowered (W : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) {s} (m : s ∈ 𝕏.self.all.sec ↑(b - a)) :
    Pole.step (lowered W) a b s = Pole.step W a b (Diagonal.PartialClassEmbedding.ground 𝕐 s) := by
  rw [Pole.step, act_lowered W (of_mem ..), Tests.Filtration.Map.alg_of _ m]; rfl

variable {B : Ground} {A : B.Tame tripleUltrafilter}

omit [NeZero d] in
theorem _root_.FormsAsCovers.Summit.Prime.Inner.acts_under (R : Inner 𝕐 H A) (h : B.SplitsAt tripleUltrafilter) (J) : Acts.Lies (R.acts h J) ((R.under (.root 𝕐)).acts h J) := fun a b s p q m =>
  Matrix.map_injective h.ring.subtype_injective <| ((R.under _).gives h J p q m).trans <| .symm <| (R.gives h J p q (ground_mem 𝕐 m)).trans <|
    congrArg (fun s => (R.act a b fun _ => s).map A.ι) (QuaternionForms.map_move J (Diagonal.PartialClassEmbedding.ground 𝕐) (fun _ _ => funext fun _ => (UltraPower.map late 𝕐.change.hom).map_smul' ..) s).symm

namespace Ray.Above
variable (Ξ : Θ.Above 𝕐) {W : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

abbrev ray : Ray 𝕐 H N := ⟨Ξ.D, upAxes 𝕐 Θ.𝔹 (Θ.exists_axes_baseChange 𝕐), Θ.z, Θ.W, Θ.Φ, Θ.β, Ξ.on, Θ.le, Θ.cvx, rooted 𝕐 Θ.y, ⟨Θ.mem.1.map _, ground_mem 𝕐 Θ.mem.2⟩, Θ.ample, fun k i => by
    obtain ⟨𝔸, same, -, e⟩ := Θ.exists_axes 𝕐
    obtain ⟨_, m⟩ := same.1 i
    exact pow_mem_of (𝔹 := 𝔸) ((𝕐.all.axes H).central i) m fun j => ⟨k, Ideal.subset_span ⟨j, by rw [e]⟩⟩,
  fun i => let ⟨z, e⟩ := Θ.central i; ⟨rooted 𝕐 z, (value_alg (Θ.𝔹.mem i)).trans (congrArg _ e)⟩⟩

theorem link : Θ.D.Lies Ξ.D := ⟨Ξ.on.filter.trans Θ.on.filter.symm, fun i => (Ξ.on.degree i).trans (Θ.on.degree i).symm, fun i => ⟨_, _, Θ.on.kind i, Ξ.on.kind i⟩, Ξ.test⟩

variable (W) in
theorem step (b) (w : ℕ) : Pole.step (lowered W) b (b + w • Θ.Φ) (Θ.y ^ w).1 = Pole.step W b (b + w • Θ.Φ) (Ξ.ray.y ^ w).1 :=
  (step_lowered W (Θ.pole.one_mem b w)).trans (congrArg (Pole.step W _ _ ·.1) (map_pow (rooted 𝕐) Θ.y w))

theorem shuts {Z : Generic.Part W} (k : Shuts Ξ.ray.pole Z) : Shuts Θ.pole (lowPart Z) := fun b w => by rw [Ξ.step W b w]; exact k b w

theorem shuts_sum {u : ι → Deg H} {Z : Generic.Part (Summit.Strong.Defect.twists W u)} (k : Shuts Ξ.ray.pole Z) : Shuts Θ.pole (lowSum Z) := fun b w => by
  have := Ξ.shuts k b w
  rw [Pole.step, act_lowered _ (of_mem ..)] at this; rwa [Pole.step, act_lowSum (of_mem ..)]

set_option maxHeartbeats 800000 in
theorem isGood {R : Inner 𝕐 H A} {h J} {e : K →+* _} {base : Base (R.acts h J) W e} (k : base.IsGood Ξ.ray) : (base.lower (R.acts_under h J)).IsGood Θ := by
  refine ⟨fun b w => by rw [Ξ.step W b w]; exact k.inverts b w, fun a p => (intoGround 𝕐 H).proper.good k.good p, k.finite, fun m y i => ?_⟩
  obtain ⟨z, mem, deg, val⟩ : ∃ z ∈ insert Ξ.ray.form (Ξ.D.κ m).unit, z.g = y.g ∧ z.x = (intoGround 𝕐 H).map.alg y.x := by
    rw [Θ.on.kind] at i; rw [Ξ.on.kind]
    obtain rfl | rfl := i
    exacts [⟨_, .inl rfl, rfl, ((intoGround 𝕐 H).map.alg_of Θ.pole.mem).symm⟩, ⟨_, .inr rfl, rfl, ((intoGround 𝕐 H).map_form _).symm⟩]
  have := k.pole m z mem
  rw [IsPole, deg, val, value_alg y.mem, ← (Diagonal.PartialClassEmbedding.ground 𝕐).map_one] at this; exact this

end FormsAsCovers.Summit.Prime.Strong.Ray.Above
