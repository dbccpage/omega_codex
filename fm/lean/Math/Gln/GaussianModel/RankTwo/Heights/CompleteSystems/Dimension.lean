import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.ColengthUniqueness
import Gln.GaussianModel.RankTwo.MainComponent.Basic.ConstantExponents

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Lattices ValuedField Component Filter Topology MeasureTheory Set

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {a b θ θ' t : ℝ} {τ : Kind}

variable (𝓢) in
class Counted : Prop where
  out {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] : OppositeSectionBounds 𝓢 𝒰 ∧ Maximum 𝓢 𝒰 ∧ Lines 𝓢 𝒰

abbrev fam {X : I → Frame K P} (x : ∀ i, (X i).Valid) : Fam K P I := @Fam.mk _ _ _ _ (fun i => (X i).source) (fun i => (X i).kernel) fun i => (x i).hasLim

namespace Frames
variable (𝓕 : Frames 𝓢)

def vol (τ : Kind) : ℝ := ⨅ θ : Ioi (0 : ℝ), 𝓕.dim τ θ

theorem colength_raise (τ) (θ : ℝ) : 𝓕.colength (τ.raise θ) = 𝓕.colength τ + θ * 𝓕.dim τ θ := by
  rcases eq_or_ne θ 0 with rfl | n
  exacts [by simp [Kind.raise], by rw [dim, mul_div_cancel₀ _ n, add_sub_cancel]]

variable (v : τ.Valid)
include v

section
variable {𝒰 : Ultrafilter I} {X : I → Frame K P} (x : ∀ i, (X i).Valid) (l : Tendsto X 𝒰 (𝓕.frames τ.a τ.b)) (s : 𝓢.Sized 𝒰 (fun i => (X i).κ) (fam x))
include l s

theorem tendsto_complete {Y} (y : 𝓢.IsLargest 𝒰 (fun i => (X i).κ) (fam x) Y τ.m τ.k) :
    𝓢.dim 𝒰 (fun i => (X i).κ) (fam x) (fam x).lat τ.m τ.k = 𝓕.colength τ ∧ Tendsto (fun i => (X i, Y i)) 𝒰 (𝓕.complete τ) := by
  have := s.unbounded
  have r (i) : 𝓢.w ((fam x).familySample i).rank = (X i).rank := (x i).mean_rank _
  have defect := (s.tendsto_share (𝒰 := 𝒰) y.le τ.m).add (s.tendsto_gaussShare y.le τ.k); have len := s.tendsto_of_isLargest y le_rfl
  simp only [r, y.points, y.gauss, add_zero] at defect len
  have eq : 𝓢.dim 𝒰 (fun i => (X i).κ) (fam x) (fam x).lat τ.m τ.k = 𝓕.colength τ := by
    refine le_antisymm (s.dim_le_of_eventually le_rfl fun ε e => (l.eventually ((𝓕.isLeast_colength v).1 ε e)).mono fun i ⟨J, h⟩ => ?_)
      (le_of_forall_pos_le_add fun ε e => ?_)
    · have := h.le
      simp only [r, ← div_le_iff₀ (x i).rank_pos, ← div_le_iff₀ (x i).unit_pos]
      exact ⟨J, h.le, h.within, ((x i).points_le 𝓢 ..).trans h.defect, ((x i).gauss_le 𝓢 ..).trans h.defect, h.len⟩
    obtain ⟨η, p, h⟩ := 𝓕.colength_le v e
    exact ge_of_tendsto (len.add_const ε) (((l.eventually h).and (defect.eventually (ge_mem_nhds p))).mono fun i h => h.1 _ (y.le i) (y.within i) h.2)
  refine ⟨eq, 𝓕.tendsto_complete_iff.2 ⟨l, fun ε e => ?_⟩⟩
  filter_upwards [defect.eventually (ge_mem_nhds e), (eq ▸ len).eventually (ge_mem_nhds (lt_add_of_pos_right _ e))] with i a b using ⟨y.le i, y.within i, a, b⟩

end

variable [Counted 𝓢]

theorem exists_dim_eq : ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (N : Fam K P I) (κ : _), (OppositeSectionBounds 𝓢 𝒰 ∧ Maximum 𝓢 𝒰 ∧ Lines 𝓢 𝒰) ∧
    𝓢.IsFrame 𝒰 N.familySample κ τ.a τ.b ∧ ∀ θ ≥ 0, 𝓕.colength τ + θ * 𝓕.dim τ θ = 𝓢.dim 𝒰 κ N N.lat τ.m (τ.k + θ) := by
  obtain ⟨I, 𝒰, u, X, x, l, f : 𝓢.IsFrame 𝒰 (fam x).familySample _ _ _⟩ := 𝓕.exists_isFrame v.a v.b
  have := (Counted.out (𝓢 := 𝓢) 𝒰).2.1
  exact ⟨I, 𝒰, u, _, _, Counted.out 𝒰, f, fun θ p => ((𝓕.tendsto_complete (v.raise p) x l f.sized (f.sized.isLargest ..)).1.trans (𝓕.colength_raise ..)).symm⟩

theorem convexOn_dim : ConvexOn ℝ (Ici 0) fun θ => θ * 𝓕.dim τ θ := by
  obtain ⟨I, 𝒰, _, N, κ, ⟨_, _, _⟩, f, e⟩ := 𝓕.exists_dim_eq v
  refine convexOn_of_monotone_midpoint (convex_Ici 0) (fun x p y q l => ?_) fun x (p : 0 ≤ x) t q => ?_
  · linarith [e x p, e y q, f.sized.dim_mono le_rfl le_rfl (le_refl τ.m) (add_le_add (le_refl τ.k) l)]
  have k := v.k
  have l : τ.m ≤ τ.m + t := fun _ => le_add_of_nonneg_right q
  have := f.sized.dim_submodular_right le_rfl τ.m (τ.m + t) (τ.k + x + t + t) (τ.k + x + t)
  rw [sup_of_le_right l, inf_of_le_left l, max_eq_left (by linarith), min_eq_right (by linarith), f.flat.dim_add_const v.m (by positivity) q,
    f.flat.dim_add_const v.m (by positivity) q] at this
  have a := e x p; have b := e (x + t) (by positivity); have c := e (x + t + t) (by positivity)
  simp only [← add_assoc] at b c; linarith

theorem dim_mono (p : 0 < θ) (l : θ ≤ θ') : 𝓕.dim τ θ ≤ 𝓕.dim τ θ' := by
  have q := p.trans_le l
  simpa [p.ne', q.ne'] using (𝓕.convexOn_dim v).secant_mono (a := 0) self_mem_Ici p.le q.le p.ne' q.ne' l

theorem le_dim (p : 0 < θ) : τ.a * τ.b - ∫ Λ, density τ.a τ.b τ.k (τ.m Λ) ≤ 𝓕.dim τ θ := by
  obtain ⟨I, 𝒰, _, N, κ, ⟨_, _, _⟩, f, e⟩ := 𝓕.exists_dim_eq v
  have h := OppositeSectionBounds.raise (m' := τ.m + θ) f (add_nonneg v.k p.le) v.m fun _ => le_add_of_nonneg_right p.le
  have mean : ∫ Λ, ∫ t in τ.m Λ..(τ.m + θ : Level) Λ, density τ.a τ.b (τ.k + θ) t ≤ ∫ Λ, θ * density τ.a τ.b τ.k (τ.m Λ) :=
    integral_mono (τ.m.integrable_comp fun x => ∫ t in x..x + θ, density τ.a τ.b (τ.k + θ) t) ((τ.m.integrable_comp _).const_mul θ) fun Λ => by
      refine (intervalIntegral.integral_mono_on (le_add_of_nonneg_right p.le) (Continuous.intervalIntegrable (by unfold density; fun_prop) ..)
        (intervalIntegrable_const (c := density τ.a τ.b τ.k (τ.m Λ))) fun t m => ?_).trans_eq
        (by rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul])
      exact mul_le_mul (posPart_mono (by linarith [m.2])) (posPart_mono (by linarith [m.2])) (posPart_nonneg _) (posPart_nonneg _)
  rw [f.flat.dim_add_const v.m v.k p.le] at h; rw [integral_const_mul] at mean
  have := e 0 le_rfl; rw [add_zero] at this
  exact le_of_mul_le_mul_left (by linarith [e θ p.le]) p

theorem dim_le (p : 0 < θ) (l : θ ≤ τ.b) (h : ∀ Λ, τ.m Λ ∈ Icc (τ.k - min τ.a τ.b) t) (o : ∫ Λ, τ.m Λ ≤ τ.k) :
    𝓕.dim τ θ ≤ (τ.k + θ - ∫ Λ, τ.m Λ) * (τ.a + τ.b + (τ.k + θ - ∫ Λ, τ.m Λ) + 2 * (max t τ.k - τ.k)) := by
  obtain ⟨I, 𝒰, _, N, κ, ⟨_, _, _⟩, f, e⟩ := 𝓕.exists_dim_eq v
  have y := f.sized.has_largest τ.m τ.k
  have bound := Lines.dim_le (k := τ.k + θ) f y.fst v.m (fun Λ => by linarith [(h Λ).1, min_le_right τ.a τ.b]) (by linarith)
  have share := f.sized.gaussShare_le_add (𝒰 := 𝒰) y.le (τ.k + θ) τ.k
  rw [y.gauss, add_sub_cancel_left, max_eq_left p.le] at share; rw [← f.sized.dim_of_has y.fst] at bound
  rw [sup_of_le_right v.m, max_eq_left (add_nonneg v.k p.le), f.sized.dim_largest le_rfl (by linarith)] at bound
  replace bound := bound.trans (mul_le_mul_of_nonneg_left share (mul_nonneg (add_pos v.a v.b).le (by linarith)))
  have := e 0 le_rfl; rw [add_zero] at this
  refine (le_of_mul_le_mul_left (by linarith [e θ p.le]) p : _ ≤ (τ.k + θ - ∫ Λ, τ.m Λ) * (τ.a + τ.b)).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith [le_max_right t τ.k]) (by linarith)

theorem le_vol : τ.a * τ.b - ∫ Λ, density τ.a τ.b τ.k (τ.m Λ) ≤ 𝓕.vol τ := le_ciInf fun θ => 𝓕.le_dim v θ.2

theorem vol_le (p : 0 < θ) : 𝓕.vol τ ≤ 𝓕.dim τ θ := ciInf_le (f := fun θ : Ioi (0 : ℝ) => 𝓕.dim τ θ) ⟨_, forall_mem_range.2 fun θ => 𝓕.le_dim v θ.2⟩ ⟨θ, p⟩

theorem slope_le_vol (p : 0 ≤ t) (l : t ≤ θ) : θ * 𝓕.dim τ θ ≤ t * 𝓕.dim τ t + 𝓕.vol (τ.raise θ) * (θ - t) := by
  rcases l.eq_or_lt with rfl | l; · simp
  rw [← sub_le_iff_le_add', ← div_le_iff₀ (sub_pos.2 l)]
  refine le_ciInf fun ⟨δ, (q : 0 < δ)⟩ => ((𝓕.convexOn_dim v).slope_mono_adjacent (z := θ + δ) p (mem_Ici.2 (by linarith)) l (by linarith)).trans_eq ?_
  rw [dim.eq_1 _ (τ.raise θ), show (τ.raise θ).raise δ = τ.raise (θ + δ) by simp [Kind.raise, add_assoc], colength_raise, colength_raise]; simp

theorem dim_le_vol (p : 0 < θ) : 𝓕.dim τ θ ≤ 𝓕.vol (τ.raise θ) := le_of_mul_le_mul_left (by linarith [𝓕.slope_le_vol v le_rfl p.le]) p

theorem len_le_rate {H d s : ℝ} (k : τ.k = 0) (h : τ.m ≤ H) (p : 0 ≤ H) (q : 0 < d) (o : s ∈ Ioo 0 1) : ∀ᶠ y in 𝓕.complete τ, ∀ J ≤ y.1.lat,
    y.1.defect 𝓢 τ.m 0 J ≤ d → y.1.len J y.2 ≤ (τ.a + H) * (τ.b + H) * (s * H + 4 * d / s) := by
  have ⟨pa, pb, _, _⟩ := v; have s0 := o.1
  obtain ⟨C, C0, hC⟩ : ∃ C > 0, (τ.a + H) * (τ.b + H) = C := ⟨_, by positivity, rfl⟩
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt (lt_min q (by positivity : 0 < C * (d / s))) 2
  obtain ⟨η₁, η₂⟩ := lt_min_iff.1 hη
  obtain ⟨𝒳, late, transfer⟩ := 𝓕.transfer v o η0
  filter_upwards [𝓕.tendsto_frames τ late, 𝓕.eventually_holds τ η0] with ⟨X', Y⟩ m ⟨x', y⟩ J j small
  have := y.le; have := y.within; dsimp only at *
  obtain ⟨I, 𝒰, u, X, x, l, f : 𝓢.IsFrame 𝒰 (fam x).familySample _ _ _⟩ := 𝓕.exists_isFrame pa pb
  obtain ⟨_, _, -⟩ := Counted.out (𝓢 := 𝓢) 𝒰
  have r (i) : 𝓢.w ((fam x).familySample i).rank = (X i).rank := (x i).mean_rank _
  have (i : I) : ∃ Z ≤ (X i).lat, X i ∈ 𝒳 → (X i).lat ≲ Z ∧ (X i).defect 𝓢 τ.m τ.k Z ≤ 3 * d / s ∧ (X i).len (X i).lat Z ≤ (𝓕.colength τ - X'.len J Y + 2 * η) / (1 - s) := by
    by_cases n : X i ∈ 𝒳; swap; exact ⟨⊥, bot_le, (absurd · n)⟩
    obtain ⟨Z, a, b, c, d⟩ := transfer _ n _ m _ (sup_le j y.le) (by within)
    exact ⟨Z, a, fun _ => ⟨b, (le_div_iff₀' s0).2 (by linarith [x'.defect_sup_le 𝓢 τ.m τ.k J Y, y.defect, k ▸ small]),
      (le_div_iff₀' (sub_pos.2 o.2)).2 (by linarith [x'.len_sup_add j y.le y.within, y.len])⟩⟩
  choose Z le z using this
  replace z := (l.eventually late).mono z
  have share := le_of_tendsto (f.sized.tendsto_share le τ.m) (b := 3 * d / s) <| z.mono fun i z => (by
    rw [r]; exact ((x i).points_le 𝓢 _ _ _ (by within [le i])).trans z.2.1)
  have dim := (OppositeSectionBounds.dim_le f (Surface.has_zero le) le_rfl v.m C0.le fun Λ _ => by
    have : τ.m Λ ≤ H := h Λ
    rw [← hC, density, sub_zero, sub_zero, posPart_of_nonneg (by positivity), posPart_of_nonneg (by positivity), add_comm, add_comm _ τ.b]; gcongr).trans
      (mul_le_mul_of_nonneg_left share C0.le)
  have sum := f.sized.dim_le_add_length (Y := (fam x).lat) le (fun ε e => z.mono fun i z =>
    ⟨z.1, r i ▸ (div_le_iff₀ (x i).unit_pos).1 (z.2.2.trans (le_add_of_nonneg_right e.le))⟩) τ.m 0
  have top := f.flat.dim_le_const le_rfl p h p
  have eq := (𝓕.tendsto_complete v x l f.sized (f.sized.isLargest ..)).1
  rw [k] at eq; rw [eq] at sum top; rw [← sub_le_iff_le_add, le_div_iff₀ (sub_pos.2 o.2)] at sum
  replace top : 𝓕.colength τ ≤ C * H := top.trans (by rw [← hC]; gcongr <;> linarith)
  rw [hC, mul_div_assoc]; rw [mul_div_assoc] at dim
  linarith [mul_le_mul_of_nonneg_left top s0.le, mul_nonneg s0.le (f.sized.dim_nonneg (𝒰 := 𝒰) Z τ.m 0)]

end Frames
end RankTwoForms.Heights.Complete
