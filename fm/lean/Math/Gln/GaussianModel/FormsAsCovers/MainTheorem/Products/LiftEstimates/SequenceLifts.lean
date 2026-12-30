import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.NearbyModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.ModuleCompatibility

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Products.Lat Products.Lat.Stage
open Order.Ideal (principal)
open Rough (IsFlat subspaceDist dm)

variable {P ι : Type} [Divisors P] {d m C N J : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E E₁ E' : Stage F} {g h o s : Point}
  {ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ} {κ : ι → Type} [∀ n, Fintype (κ n)] {δ : ℝ} {μ : ι → ℝ}

theorem exists_eventually_isSlim₂ (E : Stage F) : ∃ x ∈ Set.Ioc 0 1, ∃ ω ≥ 0, ∀ᶠ n in F.𝒰, Rough.IsSlim (E.M n) (F.deg 1 n) x (ω * E.unit n) := by
  obtain ⟨x, k, mem⟩ := ((E.eventually_kernels 1).and (Ioc_mem_nhdsGT one_pos)).exists
  refine ⟨x, mem, ((eventually_ge_atTop 0).and k).exists.imp fun ω => .imp_right (·.mono fun n k => ?_)⟩
  replace k := k _ (F.convex_deg 1 n) ((one_smul ℝ (F.deg 1 n)).symm ▸ Rough.convex_self _)
  exact ⟨E.isSheaf n, mem, fun _ i => (k.2 _ i.1 _ (Rough.convex_self _)).mono (mul_right_comm ..).le, k.1⟩

def Feeds (μ : ι → ℝ) (Z : ∀ n, GradedSubmodules (power (E.M n) (κ n))) (h o : Point) (N : ℕ) (δ : ℝ) : Prop :=
  N • h ≤ o ∧ ∀ᶠ n in F.𝒰, IsFlat (Z n) (F.deg h n) (F.deg o n) N (δ * (μ n * E.unit n))

variable {Z : ∀ n, GradedSubmodules (power (E.M n) (κ n))} {c : Lat.Copy E E₁}

theorem Feeds.shrink (f : Feeds μ Z h o N δ) (l : J ≤ N) : Feeds μ Z h o J δ :=
  ⟨(nsmul_le_nsmul_left zero_le l).trans f.1, f.2.mono fun n k => k.move (F.convex_deg h n) (F.dom_le (R := 0) le_self_add le_self_add _ n) l⟩

theorem Feeds.isLevel (f : Feeds μ Z h o N δ) (prep : c.IsPrepared) (pos : h.Pos) (wide : J • s ≤ h) (p : 0 < δ) (q : ∀ n, 0 < μ n) :
    ∀ᶠ n in F.𝒰, IsLevel J N (c.level n) (Z n) (F.deg 1 n) (F.deg s n) (F.deg h n) (F.deg o n) (δ * (μ n * E.unit n)) := by
  obtain ⟨⟨_, -, _, -, x⟩, _, -, _, -, y⟩ := And.intro (exists_eventually_isSlim₂ E) (exists_eventually_isSlim₂ E₁)
  filter_upwards [f.2, x, y] with n k x y
  exact ⟨F.big, div_pos (E₁.pos n) (E.pos n), prep n, ⟨_, _, x⟩, ⟨_, _, y⟩, F.ample_of_rest one_pos _ n, F.ample_of_rest (pos _) _ n, F.convex_deg s n,
    convex_lift wide n, convex_lift f.1 n, mul_pos p (mul_pos (q n) (E.pos n)), k.isNear (F.convex_deg h n) (Rough.convex_self _) le_rfl⟩

theorem Lift.weight (L : Lift s m C ν E₁ E') (n) (x y : ℝ) : E₁.unit n / E.unit n * (x * (y * E.unit n)) = x * (y * E'.unit n) := by have := E.pos n; rw [L.unit]; field_simp

variable (L : Lift s m C ν E₁ E') {M : ∀ n, (E'.Y n).Mod H} {u : ι → ℝ} {pos : ∀ n, 0 < u n} {tame : F.IsTame u M}

variable (μ c Z) in
structure IsEventualLift (D : ι → Deg H) (i : ∀ n, power (E'.M n) (κ n) ≅ M n) (Z' : Bool → Sub ⟨E'.Y, _, M, pos, tame⟩) (g : Point) : Prop where
  unit : u = fun n => μ n * E'.unit n
  prepared : c.IsPrepared
  exists_isHeart (σ : Bool) (n : ι) : HasHeartRankFunctions X C (F.deg s n) (ν σ n)
  card : ∃ B, ∀ n, Fintype.card (κ n) ≤ B * μ n
  divisor (n : ι) : 0 ≤ (D n).1 ∧ Transport.Dom (X.self.all.rich H) (F.deg s n) (D n)
  kills (n : ι) (a : Deg H) : IsConvex a.1 → IsConvex (a + D n).1 → ∀ v ∈ (Z n).1 a, ∀ i, (E.M n).act a (a + D n) ((E.Y n).all.of (D n) 1) (v i) = 0
  late : m • s ≤ g
  gives (σ : Bool) ⦃p : Point⦄ : g ≤ p → L.Gives σ c (fun n => μ n * E'.unit n) p Z fun n => Rough.pre (i n).hom (Z' σ n)

set_option maxHeartbeats 800000 in
variable (d m C) in
theorem exists_outcome : ∃ J N : ℕ, ∃ Γ : ℝ, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Frame ι X H} {E E₁ E' : Stage F} {s ν} {L : Lift s m C ν E₁ E'} {κ : ι → Type}
    [∀ n, Fintype (κ n)] {μ : ι → ℝ} {u M pos tame} {Z : ∀ n, GradedSubmodules (power (E.M n) (κ n))} {c D i g h k o δ} {Z' : Bool → Sub (F := F) ⟨E'.Y, u, M, pos, tame⟩},
    IsEventualLift μ Z c L D i Z' g → Feeds μ Z h o N δ → k.Pos → k ≤ h → J • s ≤ h → g ≤ o → 0 < δ → Outcome ν D Z' h k g o (Γ * δ) := by
  obtain ⟨R, A, one, ball⟩ := Rough.exists_flat d (radius d)
  obtain ⟨J, N, Γ, Γ0, level⟩ := exists_level d m C (R + radius d)
  refine ⟨J, N + R + 1, A * Γ + 2 * Γ + 2, fun {P ι _ X H F E E₁ E' s ν L κ _ μ _ M pos tame Z c D i g h k o δ Z'} liftingCondition feeds kp le wide above δ0 => ?_⟩
  obtain rfl := liftingCondition.unit
  let W : Stage F := ⟨E'.Y, _, M, pos, tame⟩
  have hp : h.Pos := fun i => (kp i).trans_le (le i)
  obtain ⟨K, K1, top⟩ := ((eventually_ge_atTop (1 : ℝ)).and (eventually_all.2 fun i => eventually_ge_atTop (o i : ℝ))).exists
  obtain ⟨Γ', Γ0', level⟩ := level K K1
  obtain ⟨⟨x, mem, ω, ω0, slim⟩, B, card⟩ := And.intro (exists_eventually_isSlim₂ E') liftingCondition.card
  obtain ⟨S, S0, lt⟩ := ((eventually_ge_atTop 0).and (eventually_gt_atTop (∑ j ∈ range (d + 1), Sub.size (⊤ : E.Sub) (j • h + o)))).exists
  have dims := le_unit (E := E) ((tendsto_finsetSum _ fun (j : ℕ) _ => tendsto_dim_div_unit (j • h + o) (⊤ : E.Sub)).congr fun _ => (sum_div ..).symm) lt
  have big (n) : Γ * (δ * W.unit n) ≤ (A * Γ + 2 * Γ + 2) * δ * W.unit n ∧ A * (Γ * (δ * W.unit n)) ≤ (A * Γ + 2 * Γ + 2) * δ * W.unit n := by
    have := W.pos n; generalize W.unit n = u at this; constructor <;> (rw [← sub_nonneg]; ring_nf; positivity)
  have key : ∀ᶠ n in F.𝒰, ∃ V : Bool → GradedSubmodules (M n), (∀ σ, IsFlat (V σ) (F.deg h n) (F.deg o n) (radius d) (A * (Γ * (δ * W.unit n))) ∧
      ∀ a, IsConvex (a - m • F.deg s n).1 → Transport.Dom ((E.Y n).all.rich H) ((radius d : ℝ) • F.deg h n) (a - F.deg o n) →
        subspaceDist ((Z' σ n).1 a) ((V σ).1 a) ≤ subspaceDist ((Rough.pre (i n).hom (Z' σ n)).1 a) (L.rows σ c n (Z n).1 a) + 2 * (Γ * (δ * W.unit n))) ∧
      ∃ (Y : X.Over) (O : Bool → Y.Cx H), ∃ r ≥ (0 : ℝ), letI Ω := (Γ * (B * S + δ) + Γ' * (B * ω)) * W.unit n
        (∀ i, Transport.IsThick (O i) ∧ LiesOn (D n) (O i) ∧ r * Transport.size (F.deg h n) (O i) ≤ Ω) ∧ ∀ σ, Rough.IsSlight X (F.deg k n) x ((A * Γ + 2 * Γ + 2) * δ * W.unit n) Ω
          (Rough.shift (F.deg o n) (Rough.hilbert (F.deg k n) (F.deg o n) (V σ)) - r • (lifted (ν σ n) (O true) - lifted (ν σ n) (O false))) := by
    have μ0 (n) := pos_of_mul_pos_left (pos n) (E'.pos n).le
    filter_upwards [(feeds.shrink (J := N) (by omega)).isLevel liftingCondition.prepared hp wide δ0 μ0, slim, dims] with n near slim dims
    obtain ⟨O, lies, out⟩ := level near (by simpa only [one_smul] using F.convex_sub (s := 1) (t := K) (g := o) (e := 1) (by simpa using top) n) (liftingCondition.divisor n).1 (liftingCondition.divisor n).2 (liftingCondition.kills n)
    choose V reg close slight using fun σ => out (L.raise σ n) (liftingCondition.exists_isHeart σ n) slim (F.ample_of_rest (kp _) _ n) (F.convex_le le n)
    rw [L.weight] at reg close slight
    have am := F.ample_of_rest (hp _) (E'.Y n) n; have sheaf := (E'.isSheaf n).pow (κ n); have := (W.isSheaf n).lengths
    have u := E'.pos n; have := μ0 n; have few := (Nat.cast_nonneg _).trans (card n)
    have r0 := (div_pos (E₁.pos n) (E.pos n)).le
    refine ⟨fun σ => GradedSubmodules.map (i n).hom (V σ), fun σ => ⟨(ball am.axes sheaf am (convex_lift (feeds.shrink (J := R) (by omega)).1 n)
      (Rough.isNear_iff.1 ((reg σ).mono (Rough.ray_mono le_self_add)) am.axes rfl)).iso (i n), fun a cv dom => ?_⟩, _, O, _, r0, fun j => ⟨(lies j).1, (lies j).2.1, ?_⟩, fun σ => ?_⟩
    · refine le_trans ?_ ((Rough.subspaceDist_triangle _ (L.rows σ c n (Z n).1 a) ((V σ).1 a)).trans (add_le_add le_rfl ?_))
      · exact (congrArg (subspaceDist · _) (Submodule.map_comap_eq_of_surjective ((GrMod.eval _ _ a).mapIso (i n)).toLinearEquiv.surjective _)).ge.trans (Rough.subspaceDist_map_le _ _ ((i n).hom.app a).hom)
      · replace dom := dom.of_le (y := (R + radius d : ℕ)) (F.convex_deg h n) (by simp)
        rw [← L.row_eq σ c cv, two_mul]; exact add_le_add (close σ a dom).2 (close σ a dom).1
    · replace dims : ∑ j ∈ range (d + 1), Model.dim (E.M n) (F.deg (j • h + o) n) ≤ _ := dims
      simp only [F.deg_add, F.deg_nsmul] at dims
      have := E.pos n
      grw [(lies j).2.2, dims, card n, mul_left_comm, mul_add, L.weight, L.weight]
      dsimp only [W]; linarith only [mul_nonneg (mul_nonneg Γ0' ω0) (mul_nonneg few u.le)]
    · rw [Rough.hilbert_iso sheaf (W.isSheaf n) (F.ample_of_rest (kp _) _ n) (F.convex_le (le.trans ((le_self_nsmul zero_le (by omega)).trans feeds.1)) n) (i n) (Z := V σ)
        ((Rough.gc _).le_u_l _) (by rintro a _ ⟨v, m, rfl⟩; exact Set.mem_of_eq_of_mem (s := ((V σ).1 a : Set _)) congr(($((i n).hom_inv_id).app a).hom v) m)]
      refine (slight σ).mono (big n).1 ?_
      grw [card n]; dsimp only [W]; linarith only [mul_nonneg (mul_nonneg Γ0 S0) (mul_nonneg few u.le), mul_nonneg (mul_nonneg Γ0 δ0.le) (pos n).le]
  obtain ⟨V, key⟩ := skolem.1 key
  refine ⟨fun σ n => V n σ, _, fun σ => ⟨key.mono fun n k => (k.1 σ).1.mono (big n).2, fun p l u v => ?_, above, hp, (le_self_nsmul zero_le (by omega)).trans feeds.1⟩, x, mem, key.mono fun _ => And.right⟩
  refine (le_of_unit (E := W) (y := (2 * Γ + 1) * δ) (tendsto_subspaceDist_gap (E := W) p (Z' σ) (V · σ)) ?_).trans_lt (by linarith only [δ0, show 0 ≤ A * Γ * δ by positivity])
  filter_upwards [key, le_unit (E := W) (liftingCondition.gives σ l) δ0] with n key small
  exact ((key.1 σ).2 _ (convex_lift (liftingCondition.late.trans l) n) (F.dom_le u v _ n)).trans ((add_le_add small le_rfl).trans_eq (by ring))

variable (d m C) in
theorem exists_sizes : ∃ J N : ℕ, ∀ u : Fin m → ℝ, ∃ Γ : ℝ, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Frame ι X H} {E E₁ E' : Stage F} {θ ν} {L : Lift (θ • ray) m C ν E₁ E'}
    {K : Rounding F.first} {Z : (K.on E).Sub} {Z' : Bool → (K.on E').Sub} {c : Lat.Copy E E₁} {h o δ}, HasLifts F θ m C u ν → c.IsPrepared → (∀ σ, L.Gives σ c (K.on E').unit o Z (Z' σ)) →
    Feeds (E := E) K.ν Z h o N δ → h.Pos → J • θ • ray ≤ h → m • θ • ray ≤ o → 0 < δ → |∑ σ, (Z' σ).size o - ∑ i, u i * Z.size (o + (i.1 + 1) • θ • ray)| ≤ Γ * δ := by
  obtain ⟨J, N, length⟩ := exists_length d m C
  refine ⟨J, N, fun u => (length u).imp fun Γ ⟨_, length⟩ {P ι _ X H F E E₁ E' θ ν L K Z Z' c h o δ} lifts prep gives feeds pos wide late δ0 => ?_⟩
  have lim (σ) : Tendsto (fun n => dm (L.rows σ c n (Z n).1 (F.deg o n)) / (K.on E').unit n) F.𝒰 (𝓝 ((Z' σ).size o)) :=
    (tendsto_dim_div_unit o (Z' σ)).congr_dist <| squeeze_zero (fun _ => dist_nonneg) (fun n => by
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos ((K.on E').pos n)]; exact div_le_div_of_nonneg_right (Rough.abs_length_sub_le_subspaceDist ..) ((K.on E').pos n).le) (gives σ)
  refine le_of_tendsto ((tendsto_finsetSum _ fun σ _ => lim σ).sub (tendsto_finsetSum _ fun i _ => (tendsto_dim_div_unit _ Z).const_mul (u i))).abs ((feeds.isLevel prep pos wide δ0 K.pos).mono fun n near => ?_)
  have k := length (L.raise · n) near (E'.isSheaf n) (lifts.exists_isHeart · n) (lifts.sum n)
  rw [L.weight, ← mul_assoc] at k
  refine le_of_eq_of_le (congrArg _ ?_) (Frame.abs_le_of_unit (E := K.on E') k)
  simp only [mul_sub, mul_sum]
  refine congrArg₂ _ (sum_congr rfl fun σ _ => by rw [L.row_eq σ c (convex_lift late n), div_eq_inv_mul]) (sum_congr rfl fun i _ => ?_)
  have := E.pos n; have := E₁.pos n; have := K.pos n
  rw [F.deg_add, F.deg_nsmul]; simp only [L.unit]; field_simp

end FormsAsCovers.Summit.Products.First
