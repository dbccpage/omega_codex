import Gln.GaussianModel.TensorProducts.Polarisation.Slope
import Gln.GaussianModel.TensorProducts.Polarisation.TwoGraphs
import Gln.GaussianModel.TensorProducts.Polarisation.DeepRelation

noncomputable section
namespace GaussianTensorProducts.Polar
open Grand.Limit Filter Set MaxClosedConvexSet

def kept (B Ω κ : ℝ) : ℝ := min (max (B - Ω) 0) (max (2 * B - 3 * κ - Ω) 0)

variable {I P ι J : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R Q δ η : ι → ℝ} {𝒮 : Theory R P} {Ω g M : ι → P → ℝ} {B : J → ι → P → ℝ} {T : J → ι → Set P}
  {X : J → ι → (P → ℝ) → Cls P} {𝒦 : ι → MaxClosedConvexSet P}

theorem errors_subset {H B B' : P → ℝ} {G δ F} (b : ∀ p, B p ≤ B' p) : errors H B G δ F ⊆ products H B' := fun _ ⟨V, x, s, l, e⟩ =>
  have l (p) := (l p).trans (b p)
  e.elim (⟨V, x, s, l, ·.2⟩) fun ⟨_, _, b, _, e⟩ => ⟨V, _, s.mul b.mem, l, by rw [e]; ring⟩

namespace Slope
variable (s : Slope 𝒮 Ω g Q B T X)

variable (M δ η) in
def margin (i : ι) (p : P) : ℝ := δ i * majorant p + η i * (M i p - s.L i p - s.U i p)

variable (M δ) in
structure Covered : Prop where
  convex (i) : IsConvex (M i) ∧ IsConvex (𝒮.hodge i)
  size : BoundedSize R M ∧ BoundedSize R 𝒮.hodge
  upright : 𝒮.Vertical fun i p => M i p - 𝒮.hodge i p
  le (i p) : 𝒮.hodge i p ≤ M i p ∧ s.L i p + s.ψ i p + s.U i p ≤ M i p
  faint : Negligible R δ ∧ ∀ i, 0 ≤ δ i
  fibre : IsLinear R Ω ∧ ∀ i p, 0 ≤ Ω i p
  gauge : BoundedSize R g ∧ ∀ i p, 0 < g i p
  bound {u : ι → P → ℝ} : BoundedSize R u → ∀ᶠ K in huge R, ∀ i p, |u i p| ≤ K i * g i p

variable (M δ η) in
structure Fine : Prop where
  pos : Bounded R η ∧ (Bounded R fun i => (η i)⁻¹) ∧ ∀ i, 0 < η i
  le (i) : η i * (2 * s.Q' i) ≤ 1
  size (i p) : |η i * M i p| ≤ g i p
  upright (j) : AtMost R (fun i p => |η i * (2 * (M i p - 𝒮.hodge i p))|) (|B j · ·|) (𝒮.only (s.deep j)).good
  horocycles (j) : AtMost R (fun i p => max (B j i p - Ω i p) 0 - kept (B j i p) (Ω i p) (s.margin δ η M i p)) (s.b j) (𝒮.only (T j)).good

variable (M δ η 𝒦) in
structure DominantSidePolarisations where
  S : ι → Set P
  (ℓ E χ : ι → P → ℝ)
  ε : ι → ℝ
  convex (i) : (𝒦 i).Convex
  centre (i) : IsCentre (𝒮.good i) (fun p => s.L i p + (δ i * majorant p + η i * M i p)) (Ω i) (s.ψ i)
  lifts (i) : Lifts (S i) (𝒦 i) (centre i).twoGraphConvexSet
  support (j i) : ∀ p ∉ S i, B j i p ≤ s.margin δ η M i p + Ω i p / 3
  linear : IsLinear R ℓ ∧ IsLinear R fun i p => E i p - ε i * 𝒮.hodge i p
  le (i) : ε i ∈ Icc 0 (η i)
  size (i p) : |E i p| ≤ g i p ∧ |χ i p| ≤ g i p
  small (j) : AtMost R (|χ · ·|) (|B j · ·|) (𝒮.only (s.deep j)).good
  eq (i) : ∀ p ∈ S i, (𝒦 i).centre p = s.L i p + (δ i * majorant p + η i * M i p) + Ω i p + E i p + ℓ i p
  mem (i H) : (𝒦 i).Mem H → ∃ A, Around (𝒮.good i) (fun p => s.L i p + (δ i * majorant p + η i * M i p) + E i p) (Ω i) (fun p => s.ψ i p + χ i p) A ∧
    ∀ p ∈ S i, H p = A p + ℓ i p

variable (M δ η) in
@[simps] def piece (j : J) (i : ι) (d : ℝ) : Piece P where
  G := 𝒮.good i; G' := 𝒮.good i ∩ s.keep j i; T := T j i; S := univ
  B := B j i; b := s.b j i; K p := Q i * s.L i p; K' p := s.Q' i * s.L i p
  E p := max (B j i p - s.margin δ η M i p - 3⁻¹ * Ω i p) 0
  D p := kept (B j i p) (Ω i p) (s.margin δ η M i p)
  ν p := max (B j i p - Ω i p) 0 - kept (B j i p) (Ω i p) (s.margin δ η M i p)
  Q := Q i; Q' := s.Q' i; δ := d; F := s.F i; F' := s.F' i; X := X j i

variable {s}

theorem Covered.fine [Finite J] (c : s.Covered δ M) : ∀ᶠ η in tiny R, s.Fine δ η M := by
  choose a ha using fun j => (tiny_pos.and (s.gap j)).exists
  have up (j) (k : ℝ) := tiny_below (((c.upright.const_mul (.const k)).only _).trans (s.roof j))
  filter_upwards [tiny_pos, tiny_le ((Bounded.const 2).mul s.bounded), tiny_of_huge c.gauge.2 (c.bound c.size.1), eventually_all.2 (up · 2), eventually_all.2 (up · 6),
    eventually_all.2 fun j => tiny_le ((Bounded.const 3).mul (ha j).1.2.1)] with η pos le size two six gap
  refine ⟨pos, le, size, two, fun j => ?_⟩
  obtain ⟨d, ⟨e, z⟩, x, y, w⟩ := (faint_zero.and ((s.shallow j).and ((six j).and (ha j).2))).exists
  refine atMost_of (δ := fun i => 2 * d i + 3 * δ i) (by have := c.faint.1; bounded) fun i p m => ?_
  have d0 := mul_nonneg (z i) (majorant_pos p).le; have δ0 := mul_nonneg (c.faint.2 i) (majorant_pos p).le
  have b := (s.horocycles j i).2 p; have o := c.fibre.2 i p
  suffices B j i p - Ω i p ≤ s.b j i p + (2 * d i + 3 * δ i) * majorant p ∨ 3 * s.margin δ η M i p - B j i p ≤ s.b j i p + (2 * d i + 3 * δ i) * majorant p by
    have z : 0 ≤ s.b j i p + (2 * d i + 3 * δ i) * majorant p := by linarith [b.1]
    generalize s.b j i p + _ = x at *; clear * - this z; unfold kept; grind
  by_cases k : p ∈ s.deep j i
  swap; · exact .inl (by linarith [x i p ⟨m, k⟩, b.1])
  refine (min_le_iff.1 (w i p ⟨m.1, k⟩)).imp (fun _ => by linarith) fun h => ?_
  have y := le_of_abs_le (y i p ⟨m.1, k⟩)
  simp only [abs_of_nonneg (b.1.trans b.2)] at y
  have l : 3 * η i ≤ a j i := by have := gap j i; rwa [← mul_assoc, mul_inv_le_iff₀ ((ha j).1.2.2 i), one_mul, mul_comm] at this
  unfold margin
  obtain q | q := le_total 0 (𝒮.hodge i p - s.L i p - s.U i p)
  · linarith [mul_le_mul_of_nonneg_right l q]
  · linarith [mul_nonpos_of_nonneg_of_nonpos (pos.2.2 i).le q, b.1, b.2]

theorem Covered.margin_nonneg (c : s.Covered δ M) {i} (z : 0 ≤ η i) (p) : 0 ≤ s.margin δ η M i p :=
  add_nonneg (mul_nonneg (c.faint.2 i) (majorant_pos p).le) (mul_nonneg z (by linarith [(c.le i p).2, (s.size i p).1]))

set_option maxHeartbeats 800000 in
theorem DominantSidePolarisations.reach (m : s.DominantSidePolarisations δ η M 𝒦) (c : s.Covered δ M) (f : s.Fine δ η M) (j) : ∀ᶠ d in faint R, ∀ i,
    letI π := { s.piece δ η M j i (d i) with S := m.S i }
    (𝒦 i).Reach 97 fun H θ => Sums (products (fun p => 600 * Q i ^ 2 * H p) (B j i)) (Q i) (X j i π.D) ∧
      ∃ x y, π.Solved (600 * Q i ^ 2) (600 * s.Q' i ^ 2) H ((m.S i).indicator (B j i)) (600 * Q i) x ∧
        π.Solved (600 * Q i ^ 2) (600 * s.Q' i ^ 2) H (fun p => min ((s.Λ i ^ 2)⁻¹ * g i p) ((m.S i).indicator (B j i) p)) (15 * Q i * (9 + 9)) y ∧
        (cl θ - cl (𝒦 i).centre + cl (s.L i) + (η i : ℂ) • cl (M i) + (m.ε i : ℂ) • cl (𝒮.hodge i)) * X j i π.D = x + (s.Λ i : ℂ) • y := by
  obtain ⟨y, w, w', u, u', v, eq, tiny, kill, hv, hw⟩ := s.reduces j (fun i => η i + m.ε i) fun i =>
    ⟨add_nonneg (f.pos.2.2 i).le (m.le i).1, by nlinarith [f.le i, (m.le i).2, (s.le i).1, (s.le i).2]⟩
  replace hw := List.forall_iff_forall_mem.2 hw
  dsimp only [List.Forall] at hw
  filter_upwards [faint_zero, kill, s.machine j, f.horocycles j, hw.1.2, hw.2.1.2, f.upright j, m.small j, s.room j, s.shallow j, hw.2.2.1.2, hw.2.2.2.2]
    with d d0 kill machine horo lw lw' lM lχ lψ shallow lu lu' i
  have := m.convex i
  obtain ⟨one, le⟩ := s.le i
  have z := (f.pos.2.2 i).le; have b0 := (s.operator j).nonneg i; have κ := c.margin_nonneg z
  have cL := (s.convex i).1
  have cA := isConvex_majorant.const_mul (P := P) (c.faint.2 i)
  have cM := (c.convex i).1.const_mul z
  have more {a b : ℝ} (z : 0 ≤ a) (l : a ≤ b) : IsConvex fun p => b * (s.L i p + (δ i * majorant p + η i * M i p)) - a * s.L i p :=
    ((cL.const_mul (sub_nonneg.2 l)).add ((cA.add cM).const_mul (z.trans l))).congr fun _ => by ring
  have room {a} (l : Q i ≤ a) (p) : 2 * B j i p ≤ a * s.ψ i p := ((s.band j i).2 p).trans (mul_le_mul_of_nonneg_right l (s.size i p).1)
  have deep (a k o : ℝ) (h : 0 ≤ a ∧ a ≤ 2 ∧ 0 ≤ k ∧ k ≤ 3 ∧ 0 ≤ o ∧ o ≤ 1) :=
    (m.centre i).diff_deep (Λ := 4 * Q i) (u := fun p => a * B j i p - k * s.margin δ η M i p) (s := o) (by linarith)
      ((((((s.band j i).1.shrink (c := a / 2) (abs_le.2 ⟨by linarith, by linarith⟩)).1.add (cL.const_mul (c := 3 * Q i) (by linarith))).add
        ((cA.add cM).const_mul (c := 4 * Q i - k) (by linarith))).add ((cL.add (.of_unit (s.unit.1 i))).const_mul (mul_nonneg h.2.2.1 z))).congr
          fun _ => by unfold margin; ring)
      (fun p => by linarith [room (a := 4 * Q i) (by linarith) p, mul_nonneg h.2.2.1 (κ p), mul_le_mul_of_nonneg_right h.2.1 (b0 p)]) (by linarith) (by linarith)
  let π := { s.piece δ η M j i (d i) with S := m.S i }
  have dE : (m.centre i).twoGraphConvexSet.Diff univ (12 * Q i) π.E := ((deep 1 1 3⁻¹ (by norm_num)).le (by linarith)).congr (by simp [π])
  have dD : (m.centre i).twoGraphConvexSet.Diff univ _ π.D := ((deep 1 0 1 (by norm_num)).min (deep 2 3 1 (by norm_num))).congr (by simp [π, kept])
  have dν : (m.centre i).twoGraphConvexSet.Diff univ (12 * Q i) π.ν := (((deep 1 0 1 (by norm_num)).sub dD).le (by linarith)).congr (by simp [π])
  have val (p) : (0 ≤ π.E p ∧ π.E p ≤ B j i p) ∧ (0 ≤ π.D p ∧ π.D p ≤ B j i p) ∧ (π.D p = 0 ∨ B j i p ≤ 3 * π.E p) ∧ (p ∉ m.S i → π.E p = 0 ∧ π.D p = 0) := by
    have a := b0 p; have b := κ p; have o := c.fibre.2 i p; have e := m.support j i p
    simp only [π, piece_E, piece_D, kept]; clear * - a b o e; grind (splits := 30)
  have var {u} (d : (m.centre i).twoGraphConvexSet.Diff univ (12 * Q i) u) (l : ∀ p, 0 ≤ u p ∧ u p ≤ B j i p) (s : ∀ p ∉ m.S i, u p = 0) : IsVar (𝒦 i) (m.S i) (B j i) (12 * Q i) (u ·.1) :=
    ⟨⟨((m.lifts i).inside s d).const, fun _ => (abs_of_nonneg (l _).1).trans_le (l _).2, fun _ => s _⟩, fun _ => (l _).1⟩
  have host {a} (l : Q i ≤ a) : AdmitsDominatedInputs (𝒦 i) (m.S i) (B j i) (12 * a) fun p => a * s.L i p :=
    (m.lifts i).admitsDominatedInputs_of_isConvex (by linarith) (more (by linarith) (by linarith)) fun p => by linarith [room (a := 12 * a) (by linarith) p, b0 p]
  obtain ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, a₆⟩ := machine i
  have hb := s.horocycles j i
  have works : π.Works (𝒦 i) (12 * Q i) (12 * s.Q' i) := ⟨a₁, a₂, a₃, a₄, a₅, a₆, inter_subset_left, (s.flats i).1, host le_rfl, host le, by linarith, by linarith, one, le,
    d0.2 i, var dE (val · |>.1) fun p n => ((val p).2.2.2 n).1, var (dD.le (by linarith)) (val · |>.2.1) fun p n => ((val p).2.2.2 n).2, (m.lifts i).beside dν,
    (m.lifts i).diff dν, (host le).diff hb.1 fun p => (abs_of_nonneg (hb.2 p).1).trans_le (hb.2 p).2, fun _ => sub_nonneg.2 (min_le_left ..), (hb.2 · |>.1),
    fun p a b => horo i p ⟨a, b⟩⟩
  have ha : π.Q * (50 * (12 * Q i)) ≤ 600 * Q i ^ 2 := le_of_eq (by simp only [π, piece_Q]; ring)
  have hb : π.Q' * (50 * (12 * s.Q' i)) ≤ 600 * s.Q' i ^ 2 := le_of_eq (by simp only [π, piece_Q']; ring)
  have pos : 0 < 15 * Q i := by linarith
  have inv : |(15 * Q i)⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.2 pos)]; exact inv_le_one_of_one_le₀ (by linarith)
  have tol (p : P) := mul_nonneg (d0.2 i) (majorant_pos p).le
  have small {p x} (a : p ∈ 𝒮.good i) (b : p ∈ T j i) (h : p ∈ (𝒮.only (s.deep j)).good i → |x| ≤ 4 * Q i * B j i p + B j i p + 5 * (d i * majorant p)) :
      π.D p ≤ d i * majorant p ∨ |(15 * Q i)⁻¹ * x| ≤ π.E p + d i * majorant p := by
    by_cases k : p ∈ s.deep j i
    swap; · exact .inl (min_le_of_left_le (max_le (by linarith [shallow i p ⟨⟨a, b⟩, k⟩]) (tol p)))
    refine (val p).2.2.1.imp (·.trans_le (tol p)) fun l => ?_
    rw [abs_mul, abs_of_pos (inv_pos.2 pos), inv_mul_le_iff₀ pos]
    linarith [h ⟨a, k⟩, mul_le_mul_of_nonneg_left l pos.le, le_mul_of_one_le_left (b0 p) one, le_mul_of_one_le_left (tol p) one, tol p]
  have fixed {u} (dom : Dominates (fun p => 12 * Q i * (s.L i p + (δ i * majorant p + η i * M i p))) u) (z : ∀ p, 0 ≤ u p)
      (l : ∀ p ∈ (𝒮.only (s.deep j)).good i, u p ≤ Q i * B j i p + B j i p + 2 * (d i * majorant p)) :=
    works.factor ha hb ((m.lifts i).factor (by linarith) (dom.shrink inv) ((s.band j i).1.mono (more (by linarith) (by linarith))) (fun p => mul_nonneg (inv_pos.2 pos).le (z p))
      fun p => ⟨mul_nonneg zero_le_two (b0 p), room (by linarith) p⟩) fun _ _ p a b => small a b fun k => by
        rw [abs_of_nonneg (z p)]; linarith [l p k, tol p, mul_nonneg pos.le (b0 p)]
  have e1 : η i * s.Q' i ≤ 1 := by linarith [f.le i]
  have r₁ := fixed (u := fun p => w i p + η i * (M i p - 𝒮.hodge i p)) (((hw.1.1 i).1.add (((c.convex i).1.dominates.sub (c.convex i).2.dominates).const_mul z)).mono
    (((((s.convex i).2.2.const_mul z).add (cL.const_mul (c := 11 * Q i - η i * s.Q' i) (by linarith))).add ((cA.const_mul (c := 12 * Q i) (by linarith)).add
      (cM.const_mul (c := 12 * Q i - 1) (by linarith)))).congr fun _ => by ring))
    (fun p => add_nonneg ((hw.1.1 i).2 p) (mul_nonneg z (sub_nonneg.2 (c.le i p).1))) fun p k => by
      linarith [lw i p k, le_of_abs_le (lM i p k), abs_of_nonneg (b0 p), b0 p, tol p]
  have r₂ := fixed ((hw.2.1.1 i).1.mono (more (by linarith) (by linarith))) (hw.2.1.1 i).2 fun p k => by linarith [lw' i p k, b0 p, tol p]
  have r₆ := fixed ((hw.2.2.1.1 i).1.mono (more (by linarith) (by linarith))) (hw.2.2.1.1 i).2 fun p k => by linarith [lu i p k, b0 p, tol p]
  have r₇ := fixed ((hw.2.2.2.1 i).1.mono (more (by linarith) (by linarith))) (hw.2.2.2.1 i).2 fun p k => by linarith [lu' i p k, b0 p, tol p]
  have dv := ((m.centre i).diff (Λ := 2 * Q i) (u := (-v i ·)) (by linarith) (((hv i).1.add (more (a := Q i) (b := 2 * Q i) (by linarith) (by linarith))).congr fun _ => by ring)
    fun p => by rw [abs_neg]; linarith [(hv i).2 p, le_mul_of_one_le_left (s.size i p).1 one]).neg.congr fun _ _ => neg_neg _
  have dθ : (𝒦 i).maps.Diff univ 1 fun x => x.2 - (𝒦 i).centre x.1 := .of_mem mem_self (mem_const (𝒦 i).mem) zero_le_one (by simp)
  have r₃ := works.factor ha hb (u := fun x => (15 * Q i)⁻¹ * (x.2 - (𝒦 i).centre x.1 + v i x.1))
    ⟨(((IsFactor.of_diff (B := 0) dθ).1.add ((m.lifts i).beside dv)).le (by linarith)).mono fun _ _ _ => .smul inv, _,
      ((dθ.on.add ((m.lifts i).diff dv).const).smul _).le ((mul_le_of_le_one_left (by linarith) inv).trans (by linarith)), fun _ => rfl⟩ fun θ mem p a b => by
        by_cases k : p ∈ m.S i
        swap; · exact .inl (((val p).2.2.2 k).2.trans_le (tol p))
        obtain ⟨A, ⟨-, l, -⟩, e⟩ := m.mem i θ mem
        refine small a b fun n => (abs_add_le ..).trans ?_
        rw [e p k, m.eq i p k, add_sub_add_right_eq_sub, add_right_comm _ (Ω i p)]
        linarith [l p, (hv i).2 p, lψ i p n, le_of_abs_le (lχ i p n), abs_of_nonneg (b0 p), (s.size i p).1]
  have vars {G : Set P} : ∀ T ∈ [(π.D ·.1), fun _ => 0, fun _ => 0, fun _ => 0], IsVar (𝒦 i) (m.S i) (B j i) (12 * Q i) T ∧ ∀ x : P × ℝ, x.1 ∈ G → T x ≤ B j i x.1 := by
    simp only [List.forall_mem_cons]
    have := And.intro works.D.null fun (x : P × ℝ) (_ : x.1 ∈ G) => b0 x.1
    exact ⟨⟨works.D, fun _ _ => (val _).2.1.2⟩, this, this, this, nofun⟩
  have r₄ := ((kill i).2 (l := []) works.host vars rfl nofun).unit (a := 600 * Q i ^ 2) (by positivity) (by linarith [sq_nonneg (Q i)])
  have r₅ := (a₂.2 (l := []) works.host vars rfl nofun).unit (a := 600 * Q i ^ 2) (by positivity) (by linarith [sq_nonneg (Q i)])
  refine ((r₁.and <| r₂.and <| r₃.and <| r₆.and <| r₇.and <| r₄.and r₅).le (by norm_num)).mono fun H θ _ ⟨r₁, r₂, r₃, r₆, r₇, r⟩ => ?_
  simp only [List.foldr, sub_zero, abs_zero, abs_nonneg, max_eq_left, product_nil, mul_one, a₁, zero_mul] at r
  obtain ⟨y₁, y₂, y₃, s₁, s₂, s₃, e⟩ := ((r₁.mono fun _ => min_le_right ..).add (r₂.mono fun _ => min_le_right ..).neg).add (r₃.mono fun _ => min_le_right ..)
  have thin {p x} (z : 0 ≤ x) (l : x ≤ u i p + u' i p) : |(15 * Q i)⁻¹ * x| ≤ (s.Λ i ^ 2)⁻¹ * g i p := by
    rw [abs_mul, abs_of_nonneg z]
    exact (mul_le_of_le_one_left z inv).trans (l.trans ((le_inv_mul_iff₀ (pow_pos (one_pos.trans_le (s.ratio i).1) 2)).2 (tiny i p)))
  have u0 := (hw.2.2.1.1 i).2; have u1 := (hw.2.2.2.1 i).2
  have big : 1 ≤ 15 * Q i ∧ ‖((15 * Q i : ℝ) : ℂ)‖ ≤ 15 * Q i := ⟨by linarith, (Complex.norm_of_nonneg pos.le).le⟩
  refine ⟨r.2.mono (errors_subset fun p => works.D.le (p, 0)), _, _, ⟨_, _, _,
    ((s₁.smul big.1 big.2).add (r.1.mono (errors_mono (fun p => works.D.indicator (p, 0)) (fun _ => .inl) le_rfl le_rfl))).le ?_,
    (s₂.smul big.1 big.2).le ?_, (s₃.smul big.1 big.2).le (by linarith), rfl⟩,
    ((r₆.mono fun p => min_le_min_right _ (thin (u0 p) (by simpa using u1 p))).add (r₇.mono fun p => min_le_min_right _ (thin (u1 p) (by simpa using u0 p))).neg).smul big.1, ?_⟩
  · simp only [π, piece_Q]; nlinarith only [one]
  · simp only [π, piece_Q']; nlinarith only [one, le]
  replace e := congrArg (((15 * Q i : ℝ) : ℂ) • ·) e
  simp only [cl_mul (15 * Q i)⁻¹, smul_add, smul_neg, smul_mul_assoc, Complex.ofReal_inv, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 pos.ne')] at e ⊢
  have eq := eq i
  simp only [cl_add, cl_sub, cl_mul, Algebra.smul_def, Complex.ofReal_add, map_add] at e eq ⊢
  change _ * π.X π.D = _ + π.X π.D * _ + _ + (cl π.B - cl π.D - cl π.ν) * _ + _
  linear_combination e + π.X π.D * eq

end Slope
end GaussianTensorProducts.Polar
