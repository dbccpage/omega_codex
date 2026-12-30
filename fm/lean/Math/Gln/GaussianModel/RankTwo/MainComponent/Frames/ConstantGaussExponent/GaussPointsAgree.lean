import Gln.GaussianModel.RankTwo.MainComponent.Frames.ConstantGaussExponent.RowsAgree
import Gln.GaussianModel.RankTwo.Points.Rows.Grids
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.LimitNets

noncomputable section
namespace RankTwoForms.Component.Steady
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Equiv Points.Balance
open scoped BigOperators

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w g : Weight P} {A : P → K.Sub Unit} {Y Y' : K.Mod Unit} {a b d k δ u m v : ℝ}

theorem part_le (x : Net K P) (r π) (o : ∀ z, On x.sitesᶜ (A z)) (l : Y ≤ ball 0) (le : Y' ≤ Y) (ge : ball k ≤ Y') (p : 0 ≤ u) (q : u ≤ m) :
    part A Y Y' (ball (m + k)) u ⟨x, r, π⟩ ≤ x.γ.ε / x.μ * len Y (Y' ⊔ x.row A (ball (u + k)) r univ) := by
  have h : (ball (m + k) : K.Mod Unit) ≤ ball (u + k) := by gcongr
  have y := le.trans l
  have up := x.rowLen_le_add (Y := Y) (r := r) (t := seg π 0 u) o h (by sites) (by sites)
  have low := x.newton (Y := Y') (Z := ball (m + k)) (r := r) o subset_rfl (mass_seg_le π 0 p) ge (by simpa using h) (by sites) (by sites)
  have := x.le_row A (ball (u + k)) r univ; have := x.le_row A (ball (u + k)) r (seg π 0 u)
  grw [← x.rowLen_nonneg (Y := _ ⊓ _), twist_ball] at low
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (len_mono_right Y (sup_le_sup_left (x.row_mono le_rfl (subset_univ (seg π 0 u))) Y')) x.unit_pos.le)
  rw [eq_sub_of_add_eq (len_eq_of_le_left le (x.row A (ball (u + k)) r (seg π 0 u))).symm]
  simp only [part, Row.len, Net.rowLen] at *; linarith

theorem le_part (x : Net K P) (r π) (o : ∀ z, On x.sitesᶜ (A z)) (rank : ∀ z, exc ⊤ (A z) = v) (hk : 0 ≤ k) (p : 0 ≤ u) (q : u ≤ m) :
    x.γ.mass (seg π 0 u) * (k * v) ≤ part A (ball 0) (ball k) (ball (m + k)) u ⟨x, r, π⟩ := by
  have low := x.newton (Y := ball 0) (Z := twist m (twist k (ball 0))) (r := r) o subset_rfl ((mass_seg_le π 0 p).trans q) le_rfl
    (twist_le_twist_iff.2 (twist_le _ hk)) (by sites) (by sites)
  have e := x.rowLen_twist (A := A) (Y := ball 0) (Z := ball m) (r := r) (t := seg π 0 u) k
  grw [← x.rowLen_nonneg (Y := _ ⊓ _), gap_twist, gap_self hk] at low
  simp only [twist_ball, add_zero, add_comm k m, Net.total, span_ball, rank, sum_const, nsmul_eq_mul] at low e
  simp only [part, Row.len, Axis.mass]; linarith

variable {G : Grids K w} {Γ : G.Gauss g} [HasLim A] (h : Γ.Bezout A d) (rank : ∀ z, exc ⊤ (A z) = v) (hk : 0 < k) (le : Y ≤ ball 0) (ge : ball k ≤ Y)
include h rank hk le ge

theorem exists_part_near : ∃ c, ∀ u m, 0 ≤ u → u ≤ m → ∀ᶠ C in G.filter, ∀ (r : C.ρ) (π : Perm C.γ),
    (G.mean fun ω => |part A (ball 0) Y (ball (m + k)) u ⟨net C ω, r, π⟩ - u * gap A (ball 0) Y (Γ.pt C ω r)|) ≤ c := by
  refine ⟨k * d + 1 + (k * d + 1) + (k + 1) * (k * v), fun u m p q => ?_⟩
  have kill : twist k Y ≤ ball k := by grw [le]; simp
  have kill' : twist k (ball 0) ≤ Y := by simpa
  filter_upwards [h (u + k) (by positivity) 1 one_pos k hk.le _ le_rfl Y le kill', h (u + k) (by positivity) 1 one_pos k hk.le Y le _ (ge.trans le) kill,
    Grids.OnRows.on G A, G.fine one_pos, G.long u] with C one two o fine long r π
  have b {Y Z} (l : twist k Y ≤ Z) (V V' : G.Ω → K.Mod Unit) : Bdd fun ω => (C.len Y (Z ⊔ V ω) - (u + k) * len Y (Z ⊔ V' ω))⁺ :=
    have b (V : G.Ω → _) := Grids.OnRows.bdd_len (V := (Z ⊔ V ·)) ⟨k, l⟩ fun _ => le_sup_left
    (((Bdd.const _).mul (b V)).sub ((Bdd.const _).mul (b V'))).posPart
  refine (G.mean.mono (fun ω => ?_) (by unfold part; fun_prop (disch := within))
    (((b kill' (C.van A · {r} univ (u + k)) (sub <| A <| Γ.pt C · r)).add (b kill (C.van A · {r} univ (u + k)) (sub <| A <| Γ.pt C · r))).add
      (.const ((k + 1) * (k * v))))).trans (by simpa using add_le_add (one r) (two r))
  have e := congrFun (gap_add (A := A) kill' le) (Γ.pt C ω r)
  simp only [gap_self hk.le (Within.refl _)] at e
  simp only [span_ball, rank, twist_ball, add_zero, gap] at e
  have n := len_nonneg (ball 0) (Y ⊔ sub (A (Γ.pt C ω r))); have n' := len_nonneg Y (ball k ⊔ sub (A (Γ.pt C ω r)))
  have a := part_le (net C ω) r π o le_rfl le ge p q; have a' := part_le (net C ω) r π o le ge le_rfl p q
  have s := (mul_le_mul_of_nonneg_right ((sub_le_sub_left fine.2 u).trans (le_mass_seg π 0 long.2)) (by linarith)).trans (le_part (net C ω) r π o rank hk.le p q)
  have key {x y z c : ℝ} (l : x ≤ y + c) (l' : -x ≤ z + c) : |x| ≤ y⁺ + z⁺ + c :=
    abs_le'.2 ⟨by linarith [le_posPart y, posPart_nonneg z], by linarith [le_posPart z, posPart_nonneg y]⟩
  simp only [part, gap, Grid.len, Grids.OnRows.van_eq, e] at *
  apply key <;> linarith [mul_nonneg hk.le n, mul_nonneg hk.le n']

theorem le_zero_of_excess {𝒩 : Nets K w} (lim : 𝒩.IsLimit G) (row : 𝒩.ElementaryDivisorCountLE A (ball 0) b) (col : 𝒩.swap.ElementaryDivisorCountLE A (ball 0) a)
    (low : ∀ᶠ C in G.filter, ∀ r, δ ≤ 𝔼 r', G.mean fun ω => (gap A (ball 0) Y (Γ.pt C ω r) - gap A (ball 0) Y (Γ.pt C ω r'))⁺) : δ ≤ 0 := by
  obtain ⟨⟨c, near⟩, U, _, ultra, eq⟩ := And.intro (exists_part_near h rank hk le ge) lim
  obtain ⟨⟨_, -, r⟩, ⟨_, -, col⟩, _, -, r'⟩ := And.intro (row.exists_hasDeg (.refl _)) (And.intro (col.exists_hasDeg (.refl _)) (row.exists_of_le (.refl _) le (by within)))
  refine spread_le_zero (c := 4 * c) (.refl _) le r col r' hk (by simpa) fun u m p q => ?_
  have d (u) : Bdd (part A (ball 0) Y (ball (m + k)) u) := by unfold part; fun_prop (disch := within)
  have d' : Bdd (gap A (ball 0) Y) := bdd_gap (by within)
  have bdd : Bdd fun x : Net K P => 𝔼 r, 𝔼 π, excess _ ⟨x, r, π⟩ := bdd_expect (bdd_expect ((bdd_excess ((d m).sub (d u))).comp _))
  rw [twist_ball, add_zero, 𝒩.line_apply, eq]
  refine le_of_eq_of_le (by simp only [Weight.const, Weight.IsMean.mass_eq, one_mul])
    (U.mono_ae (f := fun _ => (m - u) * δ - 4 * c) (ultra ?_) (.const _) (bdd.imp fun _ h _ => Weight.abs_le_const _ fun _ => h _))
  filter_upwards [near u m p q, near m m (p.trans q) le_rfl, low, Nets.eventually_nonempty G] with C nu nm low ⟨_, _⟩
  have ne : (univ : Finset C.ρ).Nonempty := univ_nonempty
  dsimp only [excess, Set.mem_ofPred_eq]
  simp only [Nets.mean_expect (α := C.ρ), Nets.mean_expect (α := Perm C.γ)]
  refine le_expect ne fun r _ => le_expect (univ_nonempty (α := Perm C.γ)) fun π _ => ?_
  have := sub_nonneg.2 q
  grw [low r, mul_expect, ← expect_const ne (4 * c), ← expect_sub_distrib]
  refine expect_le_expect fun r' _ => ?_
  let f (u) (r : C.ρ) (ω) := part A (ball 0) Y (ball (m + k)) u ⟨net C ω, r, π⟩
  let e (r ω) := gap A (ball 0) Y (Γ.pt C ω r)
  have key := G.mean.mono (f := fun ω => (m - u) * (e r ω - e r' ω)⁺) (g := fun ω => (f m r ω - f u r ω - (f m r' ω - f u r' ω))⁺ +
    (|f m r ω - m * e r ω| + |f u r ω - u * e r ω|) + (|f m r' ω - m * e r' ω| + |f u r' ω - u * e r' ω|)) (fun ω => by
      simp only [posPart_def, mul_max_of_nonneg _ _ this, sub_mul, mul_sub]; grind) (by unfold e; fun_prop) (by unfold e f; fun_prop)
  simp only [Weight.map_add, Weight.const_mul] at key
  linarith [nu r π, nu r' π, nm r π, nm r' π]

end RankTwoForms.Component.Steady
