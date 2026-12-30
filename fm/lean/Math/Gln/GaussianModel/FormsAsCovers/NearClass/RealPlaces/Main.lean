import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.SmoothWeightProducts
import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.Embeddings

noncomputable section
namespace FormsAsCovers.Near.Copy
open Grand Grand.Limit Set Filter Topology NumberField Infinity Arch
open FormsAsCovers.Graph (Pair IsDivisor IsGauss)
open FormsAsCovers.Tests.Flat (IsUnits Label std)
open FormsAsCovers.Tube (view)
open Pole (cutOff)

variable {n j N d : ℕ} {P : Type} [Divisors P] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] {pr : P → Pair n} {W D : P → ℝ} {ε δ : ℝ}
  {t l : Fin (frank n) → Fin n → ℤ}

variable (pr j N d ε δ W D t l) in
structure Tubes where
  e : Many n P j → ℝ
  data : TrueTube (Many.pair pr) t l N ε δ (W ·.2) (D ·.2) e
  finds : ∃ C F, Deep.Finds N (fun q : Many n P j => view (q.pair pr).chain 1) (ε / 2) δ C d F ∧ e = cutOff F (W ·.2)
  weighs : ∃ M, ∀ w, IsGentle w 1 → DominatedSizeLE (fun q => w (data.g q) * min (D q.2) (e q)) M

omit [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] in
theorem Labelled.mono {c : Chain n} {e g} (le : ε ≤ δ) : Labelled c N ε e g → Labelled c N δ e g
  | .sharp z d s a l => .sharp z (d.trans le) s a l
  | .blurred h c l => .blurred (h.mono le) c l

theorem exists_tubes [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) {K} (bases : IsBases i K t l) (U : IsUnits fun p => (pr p).chain) {y : ℝ} (py : 0 < y)
    (good : ∀ p, pr p ∈ Pole.good n y) : ∃ N₀, ∀ᶠ j in atTop, ∀ᶠ ε in 𝓝[>] 0, ∀ N > N₀, ∃ δ > 0, ∃ d ≠ 0, ∃ M ≥ 0,
      ∀ W D, IsDivisor W → IsQuarter pr N d M W → IsDivisor D → 0 ≤ D → D ≤ W ⊔ 0 → Nonempty (Tubes j N d pr W D ε δ t l) := by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  obtain ⟨η, pη, isGood⟩ := Pole.exists_isGood hi two py
  replace good {j} (q : Many n P j) : Pole.IsGood η (q.pair pr) := isGood _ (Pole.mapsTo_good _ _ _ (good q.2))
  refine (exists_weighs K).imp fun N₀ weighs => (Many.isUnits U).mono fun j V => ?_
  filter_upwards [weighs, exists_tube hi two V bases pη good, self_mem_nhdsWithin] with ε weighs tube pε N big
  obtain ⟨δ, pδ, d, nd, M, pM, C, F, finds, tube⟩ := tube N (by omega)
  refine ⟨δ, pδ, d, nd, M, pM, fun W D dW under dD pD le => ?_⟩
  obtain ⟨T⟩ := tube _ (Many.divisor dW) (Many.isQuarter under) _ (Many.divisor dD) (fun _ => pD _) fun _ => le _
  have de := isWhole.div.1 T.tube.div.2
  exact ⟨_, T, ⟨C, F, finds, rfl⟩,
    weighs (W := (W ·.2)) V (fun q => Boundary.Leaf.isComplex_view hi bases.rot (q.pair pr).fixed (good q).planar (one_mem _)) N big de ((Many.divisor dD).min de)
      (fun _ => le_min (pD _) (le_max_right ..)) (fun _ => min_le_right ..) (by simpa only [Tube.view_z] using T.tube.weighs)
      fun q p => ⟨by clear * - p; grind [cutOff], (T.labelled q p).mono (half_le_self (le_of_lt pε))⟩⟩

variable (n δ) in
structure Parts where
  h : ℕ → Unimodular n
  c : ℕ → ℝ
  w : ℕ → Label n → ℝ
  size (i : ℕ) : (h i).size ≤ i + 1
  gentle (i) : IsGentle (w i) 1
  support (i y) : w i y ≠ 0 → n * dist y std ≤ δ
  rapid (q : ℕ) : Summable fun i : ℕ => |c i| * (i + 2) ^ q

open Classical in
def Parts.restrict (f : Parts n δ) (S : Set (Unimodular n)) (o : S) (one : o.1.size ≤ 1) : Parts n δ :=
  ⟨fun i => if f.h i ∈ S then f.h i else o, fun i => if f.h i ∈ S then f.c i else 0, f.w, fun i => by split_ifs; exacts [f.size i, one.trans (by simp)], f.gentle, f.support,
    fun q => (f.rapid q).of_nonneg_of_le (fun _ => by positivity) fun i => by split_ifs; exacts [le_rfl, by simp; positivity]⟩

theorem Parts.pow_le (f : Parts n δ) (i : ℕ) {k} (l : j ≤ k) : (f.h i).size ^ j ≤ (i + 2) ^ k :=
  (pow_le_pow_right₀ (f.h i).one_le l).trans (pow_le_pow_left₀ (zero_le_one.trans (f.h i).one_le) (by linarith [f.size i]) _)

theorem Many.domLE {u : Many n P j → ℝ} {M} (d : DominatedSizeLE u M) (h : Unimodular n) : DominatedSizeLE (fun p => u (h, p)) (M * h.size ^ j) :=
  let ⟨a, H, b, c⟩ := d
  ⟨fun p => (a (h, p)).trans (mul_assoc ..).ge, fun p => H (h, p), fun p => (b (h, p)).trans (mul_assoc ..).ge, c.1.2 h, c.2.2 h⟩

namespace Tubes
variable (T : Tubes j N d pr W D ε δ t l) (f : Parts n δ) {Y : Tests.Space P}

def copies (hY : IsWhole Y) (s : ℕ) :
    Copies Y (whole _) (fun p => (pr p).chain.z) W D (fun q : Many n P j => q.1.size ^ j * (pr q.2).chain.z) (W ·.2) (D ·.2) T.e T.data.m T.data.g where
  φ i := .sectR (f.h i) P
  c := f.c
  r i := (i + 2) ^ (j + 2 + s)
  w i := .mk _ ((f.gentle i).smooth.of_le one_le_two).locallyLipschitz
  copy _ _ c := (hY _).2 (c.2 _)
  fibre i := ⟨(f.h i).size ^ j, pow_pos (one_pos.trans_le (f.h i).one_le) _, f.pow_le i (by omega), rfl⟩
  same _ := rfl
  fixed _ := rfl
  one_le i := one_le_pow₀ (by linarith [i.cast_nonneg (α := ℝ)])
  abs_le i := (f.gentle i).abs_le
  band i q _ ne := (T.data.band q (f.support i _ ne)).2
  div i := isWhole.div.2 (isDivisor_of_domLE (T.weighs.choose_spec _ (f.gentle i)))
  rapid q := by simpa only [← pow_mul] using f.rapid _

theorem exists_near (hY : IsWhole Y) (U : IsUnits fun p => (pr p).chain) (concavity : IsConvex (-W)) {Θ ξ η c} (dξ : IsDivisor ξ) (dη : IsDivisor η)
    (close : ∀ q : Many n P j, max |T.data.ξ q - ξ q| |T.data.η q - η q| ≤ c * (q.1.size ^ j * (pr q.2).chain.z))
    (thom : IsThom (whole _) (frank n) (fun q : Many n P j => q.1.size ^ j * (pr q.2).chain.z) ξ η Θ) (s C : ℕ) (K : ℝ) :
    ∀ᶠ H in Polar.large P, ∀ F : Norm.Setup Y, F.z = (fun p => (pr p).chain.z) → F.H = H → F.C = C →
      ∀ {k m : ℕ} {κ : Type} [Fintype κ] {A : Norm.Atlas k F.toFibre} {τ} {u : κ → P → ℝ}, IsDivisor τ → W ≤ τ → D ∈ F.Tame → (∀ k, u k ∈ F.Tame) →
        Expansion A m τ W D u ((T.copies f hY s).patches Θ) → ∃ B ζ, IsNear F τ W D u ((T.copies f hY s).patches Θ) K B ζ := by
  have pos p := (pr p).chain.z_nonneg
  have up (q : Many n P j) := le_mul_of_one_le_left (pos q.2) (one_le_pow₀ (n := j) q.1.one_le)
  have tube := isTube_congr (isTube_mono (fun _ => Chain.z_nonneg _) (fun q => (Chain.smul_z ..).trans_le (up q)) T.data.tube)
    (isWhole.div.2 dξ) (isWhole.div.2 dη) (.of_forall fun _ q _ _ => (max_le_iff.1 (close q)).1) (.of_forall fun _ q _ _ => (max_le_iff.1 (close q)).2) fun _ _ => rfl
  obtain ⟨J, cJ, near⟩ := Copy.exists_near (Y := Y) (z := fun p => (pr p).chain.z) (W := W) (D := D) tube thom
    ⟨Many.convex (convex_z U) le_rfl, fun q => (pos _).trans (up q), Many.convex_snd concavity⟩ C K
  have large {v : ℕ → Many n P j → ℝ} {M} (d : ∀ i, DominatedSizeLE (v i) M) := eventually_dominates (R := fun i : ℕ => (i + 2) ^ (j + 2 + s)) (fun _ => by positivity)
    (Polar.summable_squares.mul_left |M|) fun i => (Many.domLE ((d i).mono (le_abs_self M)) (f.h i)).mono <| by
      grw [f.pow_le i (j.le_add_right s)]; apply le_of_eq; field_simp; ring
  obtain ⟨_, dJ⟩ := (eventually_domLE (IsConvex.isDivisor cJ)).exists
  filter_upwards [large fun _ => dJ, large fun i => T.weighs.choose_spec _ (f.gentle i)] with H a b F ez eH eC k m κ _ A τ u dτ le dD du
  exact near F ez eC ⟨(hY _).2 (convex_z U), pos, (hY _).2 concavity⟩ _ (hY.div.2 dτ) le dD du fun i => ⟨(a F hY eH i).2, b F hY eH i⟩

end Tubes
end FormsAsCovers.Near.Copy
