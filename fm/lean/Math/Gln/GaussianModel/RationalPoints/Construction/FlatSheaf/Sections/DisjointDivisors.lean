import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Lattice
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Ranks

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Rules Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [Finite ι] {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N]

variable (U N) in
structure Corners where
  (ξ₁ ξ₂ : Z → ℝ)
  (a₀ a₁ a₂ a₃ : ℝ)
  v : U
  (φ₀ φ₁ φ₃ : N)
  divisor₁ : c.spectrum.Divisor ξ₁
  divisor₂ : c.spectrum.Divisor ξ₂
  disjoint : ξ₁ ⊓ ξ₂ = 0
  width₁ : a₁ + mass ξ₁ = a₀
  width₂ : a₂ + mass ξ₂ = a₀
  width₃ : a₃ + (mass ξ₁ + mass ξ₂) = a₀
  twist₁ : φ₁.1 = φ₀.1 + c.spectrum.classOf ξ₁
  twist₂ : φ₁.1 = φ₀.1 + c.spectrum.classOf ξ₂
  twist₃ : φ₃.1 = φ₀.1 + (c.spectrum.classOf ξ₁ + c.spectrum.classOf ξ₂)

variable [c.spectrum.Growth]

namespace Spot
variable {σ : Spot c U} {s : Finset ℕ} {a a₀ : ℝ} {X Y E E₁ E₂ : L.Sub ι} (θ : ShiftEquivariantMap U c.spectrum.N) (q : Corners U N)

variable (σ s X) in
def slack : ℝ := rk (σ.H q.a₀ X) - rk (σ.H q.a₁ X) - rk (σ.H q.a₂ X) + rk (σ.H q.a₃ X) + 2 * exc (σ.sec X) (σ.Φ s X)

variable (σ s) in
structure Fits : Prop where
  n₀ : σ.Narrows s (σ.width q.a₀)
  n₁ : σ.Narrows s (σ.width q.a₁)
  n₂ : σ.Narrows s (σ.width q.a₂)
  n₃ : σ.Narrows s (σ.width q.a₃)

theorem Has.exact (x : σ.Has X) (s a) : (σ.exact s a).Has X := x.narrow

variable (x : σ.Has X) (f : σ.P.vars.Fin (σ.P.probe σ.x) X)
include x f

theorem Narrows.exact_sec (n : σ.Narrows s (σ.width a)) : (σ.exact s a).vars.Mov ((σ.exact s a).sec X) ∧ rk ((σ.exact s a).sec X) = rk (σ.H a X) ∧
    exc ((σ.exact s a).sec X) ((σ.exact s a).Φ s σ.P.top) ≤ exc (σ.sec X) (σ.Φ s X) := by
  have u := Vars.moving_of_subsheaf (n.up_sec x f).1
  rw [show σ.exact s a = n.spot by simp only [exact, n.exactWidth_eq], ← n.up.rk_eq u,
    ← n.up.exc_apply_apply u (Vars.moving_of_subsheaf (sh_values fun _ => n.spot.has_top)), (n.up_sec x f).2, n.up_values fun _ => σ.has_top]
  exact ⟨u, rfl, (excess_inf_right_le ..).trans (excess_mono₃ le_rfl (Φ_mono x σ.has_top x.le_top))⟩

theorem corner (n₀ : σ.Narrows s (σ.width a₀)) (n : σ.Narrows s (σ.width a)) {ξ} (t : c.spectrum.Divisor ξ) (e : a + mass ξ = a₀) (v : U) {φ₀ φ : N}
    (e' : φ.1 = φ₀.1 + c.spectrum.classOf ξ) :
    letI σ₀ := σ.exact s a₀; letI σ' := σ.exact s a; letI ev := (σ₀.piece N θ s).ev (v, φ₀); letI Q := σ₀.kernel ξ θ (v, φ₀)
    ∃ ε, (σ'.piece N θ s).Inside (v, φ) (σ₀.piece N θ s) (v, φ₀) Q (comass ξ) ε ∧ (∀ Y : L.Sub ι, σ.Has Y → ε (σ'.Φ s Y) = ev (σ₀.Φ s Y) ⊓ Q.pow ι) ∧
      ε (σ'.Ψ s a X) = ev (σ₀.sec X) ⊓ ev (σ₀.Φ s σ.P.top) ⊓ Q.pow ι ⊔ ε (σ'.Φ s σ.P.bot) ∧ rk (ev (σ₀.sec X) ⊓ Q.pow ι) = rk (σ.H a X) ∧
      exc (ev (σ₀.sec X) ⊓ Q.pow ι) (ev (σ₀.Φ s σ.P.top) ⊓ Q.pow ι) ≤ exc (σ.sec X) (σ.Φ s X) := by
  have w : σ.exactWidth s a + mass ξ = (σ.exact s a₀).w := by simp only [n.exactWidth_eq, n₀.exactWidth_eq, width]; linarith
  have d := ((σ.exact s a₀).vars.lifts ((σ.exact s a₀).probe N θ (v, φ₀))).fits
  let ε := (σ.exact s a).vars.ev ((σ.exact s a₀).twist ξ θ (v, φ₀))
  have h (Y : L.Sub ι) (y : σ.Has Y) : ε ((σ.exact s a).Φ s Y) = _ ⊓ ((σ.exact s a₀).kernel ξ θ (v, φ₀)).pow ι :=
    ev_twist_Φ (σ := σ.exact s a₀) d t.smooth w (y.exact ..)
  have k : ε ((σ.exact s a).sec X) = _ ⊓ ((σ.exact s a₀).kernel ξ θ (v, φ₀)).pow ι := ev_twist_sec (σ := σ.exact s a₀) d t.smooth w (x.exact ..) f
  obtain ⟨m, r, l⟩ := n.exact_sec x f
  refine ⟨ε, inside (σ := σ.exact s a₀) θ t w rfl e', h, ?_, ?_, ?_⟩
  · rw [map_Ψ ε n.exactWidth_eq x.narrow f, k, h _ σ.has_top, ← inf_inf_distrib_right]
  · exact (congrArg rk k).symm.trans ((ε.rk_eq m).trans r)
  · exact (congrArg₂ exc k (h _ σ.has_top)).symm.trans_le ((ε.exc_apply_apply m (Vars.moving_of_subsheaf (sh_values fun _ => σ.has_top.narrow))).trans_le l)

variable {q} (n : σ.Fits s q)
include n

local notation "𝒫" a => Spot.piece N (Spot.exact σ s a) θ s

omit n in
private theorem moving_Psi (a) : (σ.exact s a).vars.Mov ((σ.exact s a).Ψ s a X) :=
  Vars.moving_of_subsheaf (Class.sup _ (Class.inf _ ((x.exact s a).sh_H f a) (sh_values fun _ => has_top _)) (sh_values fun _ => has_bot _))

theorem Fits.h1_le (h : (𝒫 q.a₀).Fin E) (h₁ : (𝒫 q.a₁).Fin E₁) (h₂ : (𝒫 q.a₂).Fin E₂) (t b : ℝ) :
    (𝒫 q.a₀).h1 (q.v, q.φ₀) (𝒫 q.a₀).bot E b ≤ (𝒫 q.a₁).h1 (q.v, q.φ₁) (𝒫 q.a₁).bot E₁ (b - comass q.ξ₁) +
      (𝒫 q.a₂).h1 (q.v, q.φ₁) (𝒫 q.a₂).bot E₂ (b - comass q.ξ₂) + (𝒫 q.a₀).price (q.v, q.φ₀) E t + (|t| + |b|) *
        (dist E ((σ.exact s q.a₀).Ψ s q.a₀ X) + dist E₁ ((σ.exact s q.a₁).Ψ s q.a₁ X) + dist E₂ ((σ.exact s q.a₂).Ψ s q.a₂ X) + σ.slack s X q) := by
  obtain ⟨ε₁, i₁, -, c₁, r₁, l₁⟩ := corner θ x f n.n₀ n.n₁ q.divisor₁ q.width₁ q.v q.twist₁
  obtain ⟨ε₂, i₂, -, c₂, r₂, l₂⟩ := corner θ x f n.n₀ n.n₂ q.divisor₂ q.width₂ q.v q.twist₂
  obtain ⟨m, r, -⟩ := n.n₀.exact_sec x f
  have c₀ := map_Ψ (s := s) (σ := σ.exact s q.a₀) ((𝒫 q.a₀).ev (q.v, q.φ₀)) n.n₀.exactWidth_eq x.narrow f
  have bot a : (σ.exact s a).Φ s (σ.P.bot : L.Sub ι) = (𝒫 a).bot := (pow_Φ_lo (σ := σ.exact s a)).symm
  rw [bot] at c₀ c₁ c₂
  refine (i₁.h1_le i₂ h₁ h₂ (moving_Psi x f _) (moving_Psi x f _) h (moving_Psi x f _) c₀ c₁ c₂ t b).trans ?_
  gcongr _ + _ * (_ + ?_)
  refine (excess_inf_sup_inf_le ..).trans ?_
  obtain ⟨-, -, -, -, r₃, -⟩ := corner θ x f n.n₀ n.n₃ (q.divisor₁.add q.divisor₂) (by rw [q.divisor₁.profile.mass_add q.divisor₂.profile, q.width₃]) q.v
    (q.twist₃.trans (by rw [Zeros.Spectrum.classOf_add q.divisor₁.1 q.divisor₂.1]))
  rw [kernel_add θ q.divisor₁.smooth q.divisor₂.smooth q.disjoint, pow_inf] at r₃
  rw [slack, r₁, r₂, r₃, PartialRankEmbedding.rk_eq _ m, r]; linarith

theorem Fits.h0_le (y : σ.Has Y) (h : (𝒫 q.a₃).Fin E) (h₁ : (𝒫 q.a₁).Fin E₁) (h₂ : (𝒫 q.a₂).Fin E₂) (t b : ℝ) :
    letI S a := (σ.exact s a).Φ s Y ⊔ (σ.exact s a).Ψ s a X; letI r a := exc ((σ.exact s a).Ψ s a X) ((σ.exact s a).Φ s Y)
    (𝒫 q.a₃).h0 (q.v, q.φ₃) E (𝒫 q.a₃).top b ≤ (𝒫 q.a₁).h0 (q.v, q.φ₁) E₁ (𝒫 q.a₁).top (b + comass q.ξ₂) +
      (𝒫 q.a₂).h0 (q.v, q.φ₁) E₂ (𝒫 q.a₂).top (b + comass q.ξ₁) + (𝒫 q.a₃).price (q.v, q.φ₃) E t + (|t| + |b|) *
        (dist E (S q.a₃) + dist E₁ (S q.a₁) + dist E₂ (S q.a₂) + (r q.a₁ + r q.a₂ - r q.a₃ - r q.a₀) + σ.slack s X q) := by
  obtain ⟨ε₁, i₁, v₁, c₁, r₁, l₁⟩ := corner θ x f n.n₀ n.n₁ q.divisor₁ q.width₁ q.v q.twist₁
  obtain ⟨ε₂, i₂, v₂, c₂, r₂, l₂⟩ := corner θ x f n.n₀ n.n₂ q.divisor₂ q.width₂ q.v q.twist₂
  obtain ⟨ε₃, i₃, v₃, c₃, r₃, -⟩ := corner θ x f n.n₀ n.n₃ (q.divisor₁.add q.divisor₂) (by rw [q.divisor₁.profile.mass_add q.divisor₂.profile, q.width₃]) q.v
    (q.twist₃.trans (by rw [Zeros.Spectrum.classOf_add q.divisor₁.1 q.divisor₂.1]))
  rw [kernel_add θ q.divisor₁.smooth q.divisor₂.smooth q.disjoint] at i₃ v₃ c₃ r₃
  rw [q.divisor₁.profile.comass_add q.divisor₂.profile] at i₃
  obtain ⟨m, r, -⟩ := n.n₀.exact_sec x f
  have mov {Y : L.Sub ι} (y : σ.Has Y) a : (σ.exact s a).vars.Mov ((σ.exact s a).Φ s Y) := Vars.moving_of_subsheaf (sh_values fun _ => y.narrow)
  have sum a := Class.sup _ (mov y a) (moving_Psi x f a)
  have absorb {a} {ε : PartialRankEmbedding (σ.exact s a).vars.Mov L} {A C} (v : ε ((σ.exact s a).Φ s Y) = A)
      (e : ε ((σ.exact s a).Ψ s a X) = C ⊔ ε ((σ.exact s a).Φ s σ.P.bot)) : ε ((σ.exact s a).Φ s Y ⊔ (σ.exact s a).Ψ s a X) = A ⊔ C := by
    rw [ε.map_sup (mov y a) (moving_Psi x f a), e, sup_left_comm, sup_eq_left.2 (ε.mono (mov σ.has_bot a) (mov y a) (Φ_mono σ.has_bot.narrow y.narrow y.bot_le)), v, sup_comm]
  have c₀ := absorb rfl (map_Ψ (σ := σ.exact s q.a₀) ((𝒫 q.a₀).ev (q.v, q.φ₀)) n.n₀.exactWidth_eq x.narrow f)
  refine (i₁.h0_le i₂ h₁ h₂ (sum _) (sum _) i₃ h (sum _) (absorb (v₃ Y y) c₃) (absorb (v₁ Y y) c₁) (absorb (v₂ Y y) c₂) t b).trans ?_
  gcongr _ + _ * (_ + ?_ + ?_)
  · rw [excess_inf_sup_inf_eq, ← pow_inf, ← v₁ Y y, ← v₂ Y y, ← v₃ Y y, ← c₀, PartialRankEmbedding.rk_eq _ (sum _), PartialRankEmbedding.rk_eq _ (mov y _), ε₁.rk_eq (mov y _), ε₂.rk_eq (mov y _), ε₃.rk_eq (mov y _)]
    simp only [exc, sup_comm (Ψ ..)]; linarith
  · refine (excess_inf_sup_inf_le ..).trans ?_
    rw [slack, ← pow_inf, r₁, r₂, r₃, PartialRankEmbedding.rk_eq _ m, r]; linarith

end Spot

namespace Master.HasDegree
variable [FiniteDimensional ℝ U] {W : Stages c U I} {M : Master W} {s : M.Part} {A η : ℝ} {𝒰 : Ultrafilter I} {X : W.Family ι} (d : M.HasDegree s A)
  (q : Corners U N)
include d

theorem fits (free : ∀ a i j, (M.spot i j).Free (s i j) a) : ∀ᶠ i in M.ultra 𝒰, ∀ j, (M.spot i j).Fits (s i j) q := M.eventually <| .of_forall fun n => by
  have h a := d.eventually_narrows (free a) n
  filter_upwards [h q.a₀, h q.a₁, h q.a₂, h q.a₃] with m a b e f
  filter_upwards [a, b, e, f] with γ a b e f j using ⟨a j, b j, e j, f j⟩

theorem below_slack (h : W.Fin X) : M.Below (fun i j => (M.spot i j).slack (s i j) (X i.1 j) q) fun n j =>
    letI f := (W n j).h0 M.x (W n j).bot (X n j); f q.a₀ - f q.a₁ - f q.a₂ + f q.a₃ := fun n j η p => by
  let P := W n j
  let B := P.ev M.x (P.bot : L.Sub ι)
  have b : IsSubbundlePair ⊥ B := isSubbundlePair_bot (P.fin_bot.bundle_stage_eval _)
  have near a : ∀ᶠ m in atTop, ∀ γ, |2 * (M.F m).width * rk ((M.spot (n, m, γ) j).H a (X n j)) -
      (P.h0 M.x P.bot (X n j) a + 2 * ((a + P.shift M.x + (M.pole m).order) * rk B - ht B))| ≤ η / 8 := by
    filter_upwards [M.eventually_width n j a, ((tendsto_h1 b).comp (tendsto_atTop_add_const_left _ (a + P.shift M.x) M.order)).eventually_le_const
      (by positivity : 0 < η / 16)] with m l k γ
    have x := M.has_spot h.1 (n, m, γ) j
    have e : (M.spot (n, m, γ) j).width a = a + P.shift M.x + (M.pole m).order := by simp only [Spot.width, Piece.shift, P]; ring
    have u := x.h0_movingSubsheaf_bounds (h.fin ..) a
    rw [Spot.movingSubsheaf_bot, Vars.h1, PHom.map_bot] at u
    change 2 * (_ - h0 ⊥ B _) ∈ Set.Icc (P.h0 M.x P.bot (X n j) a - 2 * h1 ⊥ B ((M.spot (n, m, γ) j).width a)) (P.h0 M.x P.bot (X n j) a) at u
    have v := h0_sub_h1 ⊥ B (a + P.shift M.x + (M.pole m).order)
    rw [← x.rk_H (l γ), e] at u
    simp only [ht_bot, rk_bot, sub_zero, Function.comp] at v k
    have := h1_nonneg b (a + P.shift M.x + (M.pole m).order)
    exact abs_le.2 ⟨by linarith [u.1], by linarith [u.2]⟩
  filter_upwards [near q.a₀, near q.a₁, near q.a₂, near q.a₃] with m h₀ h₁ h₂ h₃
  filter_upwards [d.eventually_width_mul_excess_le h.1 n m j (by positivity : 0 < η / 8)] with γ e
  unfold Spot.slack
  linear_combination (abs_le.1 (h₀ γ)).2 + (abs_le.1 (h₁ γ)).1 + (abs_le.1 (h₂ γ)).1 + (abs_le.1 (h₃ γ)).2 + 4 * e + 2 * rk B * (q.width₃ - q.width₁ - q.width₂)

theorem eventually_le_of_below (pos : 0 < A) {f g} (h : M.Below f g) (t : Tendsto (fun n => (W n).sum (g n)) 𝒰 (𝓝 0)) (p : 0 < η) :
    ∀ᶠ i in M.ultra 𝒰, (M.stages N s i).sum (f i) ≤ η := M.eventually <| (t.eventually_lt_const (mul_pos p pos)).mono fun n small => by
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt (sub_pos.2 small) (∑ j, (W n).weight j)
  filter_upwards [eventually_all.2 fun j => h n j δ q] with m e
  have lim := tendsto_finsetSum .univ fun j _ => (tendsto_const_nhds (x := (W n).weight j * (g n j + δ))).div (d.tendsto_degree n m j) pos.ne'
  filter_upwards [eventually_all.2 e, lim.eventually_le_const (u := η) (by
    rw [← Finset.sum_div, div_lt_iff₀ pos]; simpa [Stage.sum, mul_add, Finset.sum_add_distrib, Finset.sum_mul, lt_sub_iff_add_lt'] using l)] with γ e k
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) k
  have := (W n).nonneg j; have := (M.good γ).pos
  grw [Pi.div_apply, ← e j]; apply le_of_eq; dsimp only; ring

end Master.HasDegree
end GaussianFoundations.Points.Construction.Flat
