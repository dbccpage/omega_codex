import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.TameSequence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Finset Model Model.Over
open Grand.Limit (Divisors)
open Products (GradedSubmodules Shifted)
open Products.Rough (ex dm HasLengths ex_eq dim_map_eq_sub_dim_inf_ker dim_submodule_mono convex_of convex_add convex_smul convex_nsmul)
open Transport (IsAmple)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c e o : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

open Grand Grand.Variety Topology Yoneda
open Split (row bar whole)
open FormsAsCovers.Summit.Products.Lat (Stage Presented Dir grid Margins)
open FormsAsCovers.Summit.Products.Generic (Site relations)
open scoped NNRat

variable {B : Ground} {A : B.Tame tripleUltrafilter} {R : Inner Y H A} {k : ℕ} {g : ℕ → Deg H} {u : ℕ → ℝ}

variable (R M g u) in
def Sees : Prop := ∀ ⦃α β : Type⦄ [Fintype α] [Fintype β] ⦃a : α → Deg H⦄ ⦃b : β → Deg H⦄ ⦃s : β → α → Y.Ring⦄, (∀ i, Cvx (a i).1) → (∀ j, Cvx (b j).1) →
  (∀ j i, s j i ∈ Y.all.sec ↑(b j - a i)) → Tendsto (fun k => blockRank M (a · + g k) (b · + g k) (fun j i => Y.all.of (b j - a i) (s j i)) / u k) atTop
    (𝓝 (Mx.rk (.of fun (j : Σ j, Fin (R.n (b j))) (i : Σ i, Fin (R.n (a i))) => R.act (a i.1) (b j.1) (fun _ => s j.1 i.1) j.2 i.2)))

namespace Sees
variable [HasLengths M] {U : GradedSubmodules M} (h : Sees (GradedSubmodules.quot U) R g u)
include h

theorem tendsto_bar (p : Cvx a.1) (c : Cvx b.1) (l : a ≤ b) : Tendsto (fun i => bar U (a + g i) (b + g i) / u i) atTop (𝓝 (rank R a b)) := by
  convert h (α := Unit) (β := Unit) (s := fun _ _ => 1) (fun _ => p) (fun _ => c) fun _ _ => Y.all.one (sub_nonneg.2 l) using 2
  · rw [blockRank_unit, ← Split.dim_range_equation_eq_bar, Split.equation, add_sub_add_right_eq_sub]; rfl
  exact (Mx.rk_submatrix (R.act a b 1) (Equiv.uniqueSigma fun _ : Unit => _) (Equiv.uniqueSigma fun _ : Unit => _)).symm

theorem tendsto_row (p : Cvx a.1) : Tendsto (fun i => row U (a + g i) / u i) atTop (𝓝 (rank R a a)) := by simpa only [Face.bar_self] using h.tendsto_bar p p le_rfl

theorem tendsto_interiorKoszulLength_div {z : Fin k → _} (m : ∀ i, Subtype.val (z i) ∈ Y.all.deg H e) (p : Cvx a.1) (c : Cvx e.1) :
    Tendsto (fun i => Products.Rough.submoduleKoszulLength z e (whole U) (a + g i) / u i) atTop (𝓝 (interiorKoszulLength R z e a)) := by
  have cv (U : Finset (Fin k)) : Cvx (a + #U • e).1 := p.add (convex_nsmul c _)
  have key {a b} (eq : ∀ U : Finset (Fin k), a + #U • e = b U) :
      Products.Rough.submoduleKoszulLength z e (whole U) a = ∑ T, row U (b T) - 2 * blockRank (GradedSubmodules.quot U) b b fun U T => (RamanujanBound.Koszul.coef z U T).1 := by
    obtain rfl := funext eq
    rw [Products.Rough.submoduleKoszulLength, Products.Rough.homol, Split.dim_chains, Split.chains_top, Submodule.map_top]; simp only [← Split.dim_top_quot_eq_row]; rfl
  refine ((tendsto_finsetSum _ fun U _ => h.tendsto_row (cv U)).sub ((h cv cv fun U V => Y.all.value_mem (coef_mem m a U V)).const_mul 2)).congr fun i => ?_
  rw [key (b := fun U => a + #U • e + g i) fun _ => by abel]
  simp only [Y.all.of_value (coef_mem m a _ _), ← sum_div]; ring

end Sees

section
variable [HasLengths M] {U : GradedSubmodules M} {δ : ℝ}

theorem interiorKoszulLength_shift_le {z : Fin k → _} (m : ∀ i, Subtype.val (z i) ∈ Y.all.deg H e) (l : a ≤ b) (h : ∀ n ≤ k, Split.loss U (a + n • e) (b + n • e) ≤ δ) :
    Products.Rough.submoduleKoszulLength z e (whole U) b ≤ Products.Rough.submoduleKoszulLength z e (whole U) a + 2 ^ k * δ := by
  simpa only [sub_self, show Y.all.cen (0 : Deg H) 1 = 1 from Subtype.ext Y.all.of_one, one_mul] using
    Split.defect_raise_degree_le (Z := whole U) m le_rfl l fun n k => (Split.miss_whole ..).trans_le (h n k)

theorem defect_whole_le_two_mul (pos : 0 ≤ e) (h : Split.loss U a (a + e) ≤ δ) : Products.Rough.submoduleKoszulLength (fun _ : Fin 1 => Y.all.cen e 1) e (whole U) a ≤ 2 * δ := by
  have z : 0 ≤ δ := by rw [Split.loss] at h; linarith [Split.bar_le_left U a (a + e), Split.bar_le_right U a (a + e)]
  have key {a b} (p : a + 0 • e = b) (q : a + 1 • e = b + e) : bar U b (b + e) ≤ dm (Products.Whole.diff (GradedSubmodules.quot U) (fun _ : Fin 1 => Y.all.cen e 1) e a).range := by
    rw [← Split.dim_range_equation_eq_bar, Split.equation, add_sub_cancel_left, ← q, ← p]
    refine le_trans (dim_submodule_mono ?_) ((dim_map_eq_sub_dim_inf_ker (.proj (φ := fun T : Finset (Fin 1) => (GradedSubmodules.quot U).obj (a + #T • e)) {0}) _).trans_le (sub_le_self _ ENNReal.toReal_nonneg))
    rintro _ ⟨v, rfl⟩
    refine ⟨_, ⟨Pi.single ∅ v, rfl⟩, ?_⟩
    rw [LinearMap.proj_apply, Products.Whole.diff, Model.block, LinearMap.pi_apply, LinearMap.sum_apply, Fintype.sum_eq_single ∅ fun _ n => by simp [n]]
    simp [RamanujanBound.Koszul.coef, RamanujanBound.Koszul.sign]; rfl
  rw [Products.Rough.submoduleKoszulLength, Products.Rough.homol, Split.dim_chains, Split.chains_top, Submodule.map_top, Fintype.sum_eq_add ∅ {0} (by decide) fun T n => absurd n (by clear * -; revert T; decide)]
  have one := (Split.dim_top_quot_eq_row U (a + 0 • e)).trans (congrArg _ (show _ = a by simp)); have two := (Split.dim_top_quot_eq_row U (a + 1 • e)).trans (congrArg _ (show _ = a + e by simp))
  rw [Split.loss] at h
  exact (congrArg (· - _) (congrArg₂ (· + ·) one two)).trans_le (by linarith [@key a a (by simp) (by simp)])

end

variable [NeZero d] {F : Products.Lat.Frame ι X H} {W : Stage F} {S : Site W} {ν : ι → Deg H} {δ m : ℝ}

theorem fault_eq (x : F.Axis) (θ n i) : S.fault x θ (fun _ => S.rel) n i =
    Products.Rough.submoduleKoszulLength (fun j => (W.Y n).all.cen (F.deg (x.i.by θ) n) ((W.vertex x θ j).1 n)) (F.deg (x.i.by θ) n) (whole (S.N n)) (F.deg (S.far i) n) := by
  suffices ∀ a, (fun U : Finset (Fin (x.r + 1)) => F.deg (S.far i) n + #U • F.deg (x.i.by θ) n) = a → letI V := Submodule.pi .univ ((S.N n).1 <| a ·)
      2 * ex ⊤ ((W.koszul x θ n a).range ⊔ V) - ex ⊤ V = _ from this (fun U => F.deg (S.far i + #U • x.i.by θ) n) (funext fun _ => by rw [F.deg_add, Summit.Near.Second.deg_nsmul])
  rintro _ rfl
  have key {V : Type} [AddCommGroup V] [Module (W.Y n).Cᵐᵒᵖ V] [Products.Rough.Finite' (W.Y n).C V] (A B : Submodule (W.Y n).Cᵐᵒᵖ V) :
      2 * ex ⊤ A - ex ⊤ B = dm (⊤ : Submodule (W.Y n).Cᵐᵒᵖ V) + dm B - 2 * dm A := by rw [ex_eq ⊤ A, ex_eq ⊤ B, top_inf_eq, top_inf_eq]; ring
  rw [Split.koszulLength_whole, Split.chains_top, Products.Rough.chains_zero]; exact key ..

variable (S) in
def IsSoft : Prop := ∀ ⦃g a ν⦄, F.Near g a → F.Tiny ν → ∀ δ > 0, ∀ᶠ n in F.𝒰, Cvx (ν n).1 → ∀ s ∈ (W.Y n).all.sec (ν n), IsUnit s → ∀ i,
  loss (Y := W.Y n) (GradedSubmodules.quot (S.N n)) (a n + F.deg (S.far i) n) (a n + ν n + F.deg (S.far i) n) s ≤ δ * S.unit n i

theorem IsSoft.loss_le (soft : IsSoft S) {g a} (near : F.Near g a) (tiny : F.Tiny ν) (cv : ∀ n, Cvx (ν n).1 ∧ 0 ≤ ν n) (pos : 0 < δ) :
    ∀ᶠ n in F.𝒰, ∀ i, Split.loss (S.N n) (a n + F.deg (S.far i) n) (a n + ν n + F.deg (S.far i) n) ≤ δ * S.unit n i := (soft near tiny δ pos).mono fun n h i => by
  refine le_of_eq_of_le ?_ (h (cv n).1 1 ((W.Y n).all.one (cv n).2) isUnit_one i)
  have fin a := (show HasLengths (GradedSubmodules.quot (S.N n)) from inferInstance) a |>.1
  rw [loss_eq (fin _) (fin _), Split.loss, ← Split.dim_top_quot_eq_row, ← Split.dim_top_quot_eq_row, ← Split.dim_range_equation_eq_bar]; rfl

theorem IsSoft.vertices (soft : IsSoft S) (tiny : F.Tiny ν) (cv : ∀ n, Cvx (ν n).1 ∧ 0 ≤ ν n) {x θ g} (pos : 0 < δ) (h : S.GenericLengthLe ((S.add g).fault x θ fun _ => S.rel) δ) :
    ∀ᶠ n in F.𝒰, ∀ {B} {A : Ground.Tame B tripleUltrafilter} {R : Inner (W.Y n) H A} {w}, 0 < w → Sees (GradedSubmodules.quot (S.N n)) R (fun i => F.deg (S.far i) n) (S.unit n · / w) →
      interiorKoszulLength R (fun j => (W.Y n).all.cen (F.deg (x.i.by θ) n) ((W.vertex x θ j).1 n)) (F.deg (x.i.by θ) n) (F.deg g n + ν n) ≤ 2 * δ * w := by
  filter_upwards [h, (Set.finite_Iic (x.r + 1)).eventually_all.2 fun l _ => soft.loss_le (F.near_deg (g + l • x.i.by θ)) tiny cv (δ := δ / 2 ^ (x.r + 1)) (by positivity)]
    with n h small B A R w w0 sees
  have mem j := FormsAsCovers.Tests.Filtration.of_mem (F := (W.Y n).all) (F.deg (x.i.by θ) n) ((W.vertex x θ j).1 n).1
  refine le_of_tendsto (sees.tendsto_interiorKoszulLength_div mem ((F.convex_deg g n).add (cv n).1) (F.convex_deg ..)) (h.mono fun i h => ?_)
  have u := W.pos n
  rw [fault_eq, show (S.add g).far i = g + S.far i by simp only [Site.far]; abel, F.deg_add] at h
  have := interiorKoszulLength_shift_le (z := fun j => (W.Y n).all.cen _ ((W.vertex x θ j).1 n)) (U := S.N n) (a := F.deg g n + F.deg (S.far i) n) (b := F.deg g n + ν n + F.deg (S.far i) n) mem
    (by simpa using (cv n).2) fun l k => le_of_eq_of_le (by rw [F.deg_add g, Summit.Near.Second.deg_nsmul]; congr 1 <;> abel) (small l k i)
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)] at this
  rw [div_div_eq_mul_div, div_le_iff₀ (by unfold Site.unit; positivity)]; linear_combination w * (this + h)

theorem IsSoft.equation (soft : IsSoft S) {g a} (near : F.Near g a) (tiny : F.Tiny ν) (cv : ∀ n, Cvx (ν n).1 ∧ 0 ≤ ν n) (pos : 0 < δ) :
    ∀ᶠ n in F.𝒰, ∀ {B} {A : Ground.Tame B tripleUltrafilter} {R : Inner (W.Y n) H A} {w}, 0 < w → Sees (GradedSubmodules.quot (S.N n)) R (fun i => F.deg (S.far i) n) (S.unit n · / w) → Cvx (a n).1 →
      interiorKoszulLength R (fun _ : Fin 1 => (W.Y n).all.cen (ν n) 1) (ν n) (a n) ≤ 2 * δ * w := by
  filter_upwards [soft.loss_le near tiny cv pos] with n h B A R w w0 sees c
  refine le_of_tendsto' (sees.tendsto_interiorKoszulLength_div (fun _ => FormsAsCovers.Tests.Filtration.of_mem ..) c (cv n).1) fun i => ?_
  have u := W.pos n
  rw [div_div_eq_mul_div, div_le_iff₀ (by unfold Site.unit; positivity)]; linear_combination w * defect_whole_le_two_mul (cv n).2 (add_right_comm (a n) _ _ ▸ h i)

theorem exists_isRound (d : ℕ) [NeZero d] : ∃ N : ℕ, ∀ r, ∀ᶠ i in atTop, ∃ C : ℕ, ∀ {P ι J : Type} [Divisors P] [Fintype J] {X : Summit.Model P d} {H} {F : Products.Lat.Frame ι X H}
    {W : Stage F} {S : Site W} {ν ξ : ι → Deg H} {x : J → F.Axis} {θ : J → ℚ≥0} {g δ k}, letI e j := (x j).i.by (θ j)
    IsSoft S → F.Tiny ν → (∀ n, IsAmple ((W.Y n).all.rich H) (ν n) ∧ 0 ≤ ν n) → F.Tiny ξ → (∀ n, Cvx (ξ n).1 ∧ 0 ≤ ξ n) →
    Fintype.card J ≤ r → (∀ j, (x j).r ≤ r) → 0 < δ → N * 2 ^ i ≤ k →
    (∀ c : J → ℕ, (∀ j, c j ≤ 2 * (N * 2 ^ i)) → ∀ j, S.GenericLengthLe ((S.add (g + ∑ l, c l • e l)).fault (x j) (θ j) fun _ => S.rel) δ) →
    ∀ᶠ n in F.𝒰, ∀ {K : Type} [OpField K] [Consts (W.Y n).C K] [Serves (W.Y n).C K] {E} {T : NearSectionPair (Y := W.Y n) (F := K) H E} {B} {A : Ground.Tame B tripleUltrafilter} {Z : Sites T A}
      {M : (W.Y n).Mod H} [HasLengths M] {U : GradedSubmodules M} {o w} (q : Face o U Z), 0 < w → Sees (GradedSubmodules.quot (S.N n)) q.inner (fun i => F.deg (S.far i) n) (S.unit n · / w) →
      IsRound q.inner (2 ^ i • (∑ j, F.deg (e j) n + ν n)) (F.deg g n + (N * 2 ^ i) • ∑ j, F.deg (e j) n + k • ν n + ξ n) (C * (2 * δ * w)) := by
  obtain ⟨N, h⟩ := exists_coarse d
  refine ⟨N + 1, fun r => (h (r + 1)).mono fun i => .imp fun C coarse P ι J _ _ X H F W S ν ξ x θ g δ k soft tiny am little up few short pos large small => ?_⟩
  classical
  generalize eq : (N + 1) * 2 ^ i = L at *
  have cv (l : ℕ) n := And.intro ((convex_nsmul (am n).1.cv l).add (up n).1) (add_nonneg (nsmul_nonneg (am n).2 l) (up n).2)
  have both (l : ℕ) := Products.Lat.Frame.Tiny.add (tiny.nsmul l) little
  have each c (m : c ∈ Set.Iic fun _ : J => 2 * L) l (_ : l ∈ Set.Iic (k + L)) := (eventually_all.2 fun j => soft.vertices (both l) (cv l) pos (small c m j)).and <|
    soft.equation (Products.Lat.Frame.Tiny.congr (b := F.deg (g + ∑ j, c j • (x j).i.by (θ j)) + (l • ν + ξ) - F.deg (g + ∑ j, c j • (x j).i.by (θ j))) (both l) (by simp)) tiny
      (fun n => (am n).imp_left (·.cv)) pos
  filter_upwards [(Set.finite_Iic _).eventually_all.2 fun c m => (Set.finite_Iic _).eventually_all.2 (each c m)] with n all K _ _ _ E T B A Z M _ U o w q w0 sees
  refine coarse (ι := Option J) q (k := (·.elim 1 fun j => (x j).r + 1)) (e := (·.elim (ν n) fun j => F.deg ((x j).i.by (θ j)) n))
    (Option.rec (fun _ => (W.Y n).all.cen (ν n) 1) fun l j => (W.Y n).all.cen (F.deg ((x l).i.by (θ l)) n) ((W.vertex (x l) (θ l) j).1 n)) (by simpa)
    (Option.rec ⟨by simp, (am n).1.cv, fun _ => FormsAsCovers.Tests.Filtration.of_mem ..⟩ fun j => ⟨Nat.succ_le_succ (short j), F.convex_deg .., fun _ => FormsAsCovers.Tests.Filtration.of_mem ..⟩)
    (add_comm (ν n) _ ▸ (am n).1.add (sum_mem fun _ _ => F.convex_deg ..))
    (convex_of (convex_nsmul (a := ∑ j, F.deg ((x j).i.by (θ j)) n + ν n) (((W.Y n).all.rich H).nef.add_mem (sum_mem fun _ _ => F.convex_deg ..) (am n).1.cv) r)
      (by rw [Fintype.sum_option]; dsimp only [Option.elim]; module)) (by positivity) fun j p u b => ?_
  have near l : |j + u l| ≤ L := by grw [abs_add_le, p, b, ← eq]; push_cast; linarith
  choose c val using fun l => Int.eq_ofNat_of_zero_le (a := L + (j + u (some l))) (by linarith [abs_le.1 (near l)])
  obtain ⟨l, last⟩ := Int.eq_ofNat_of_zero_le (a := k + (j + u none)) (by have := abs_le.1 (near none); omega)
  obtain ⟨one, two⟩ := all c (fun l => by have := abs_le.1 (near l); have := val l; dsimp; omega) l (by have := abs_le.1 (near none); rw [Set.mem_Iic]; omega)
  have row : F.deg g n + L • ∑ j, F.deg ((x j).i.by (θ j)) n + k • ν n + ξ n + j • (∑ j, F.deg ((x j).i.by (θ j)) n + ν n) + ∑ l, u l • l.elim (ν n) (fun j => F.deg ((x j).i.by (θ j)) n) =
      F.deg (g + ∑ j, c j • (x j).i.by (θ j)) n + (l • ν n + ξ n) := by
    rw [F.deg_add, show F.deg (∑ j, c j • (x j).i.by (θ j)) n = ∑ j, F.deg _ n from map_sum (⟨⟨(F.deg · n), by simp [Products.Lat.Frame.deg]⟩, (F.deg_add · · n)⟩ : _ →+ Deg H) ..]
    simp only [Summit.Near.Second.deg_nsmul]
    simp only [← natCast_zsmul, ← val, ← last, add_smul, sum_add_distrib, Fintype.sum_option, Option.elim, smul_add, Finset.smul_sum]; abel
  have convex := (F.convex_deg (g + ∑ j, c j • (x j).i.by (θ j)) n).add (cv l n).1
  rw [row]; exact ⟨convex, Option.rec (two w0 sees convex) (one · w0 sees)⟩

theorem loss_near {g a} (near : F.Near g a) (pos : g.Pos) (tiny : F.Tiny ν) (d0 : 0 < δ) :
    ∀ᶠ n in F.𝒰, Cvx (a n).1 ∧ (Cvx (ν n).1 → ∀ s ∈ (W.Y n).all.sec (ν n), IsUnit s → loss (W.M n) (a n) (a n + ν n) s ≤ δ * W.unit n) := by
  obtain ⟨⟨μ, p, above⟩, K, below⟩ := And.intro (Products.Lat.Frame.Tiny.above near pos) (Products.Lat.Frame.Tiny.near_below near pos)
  obtain ⟨x, x0, l⟩ := exists_between (lt_min (half_pos p) one_pos); rw [lt_min_iff] at l
  obtain ⟨m, κ, k0, h⟩ := Ends.exists_modulus W ⟨x0, l.2.le⟩ K
  obtain ⟨θ, i, small⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) (nhdsWithin_le_nhds
    (((Real.continuous_rpow_const k0.le).tendsto 0 |>.const_mul m).eventually_le_const (u := δ) (by simpa [k0.ne'])))).exists
  filter_upwards [above, below, h, tiny _ (mul_pos i.1 x0)] with n above below h tiny
  refine ⟨below.1, fun c s mem unit => (h θ i _ _ (convex_add above (convex_smul (F.convex_deg 1 n) (t := μ - 2 * x) (by linarith))) below.2 (convex_of c) (convex_of tiny.2) s
    (by simpa using mem) unit).trans (mul_le_mul_of_nonneg_right small (W.pos n).le)⟩

theorem isSoft {r : Presented W} {s t} (taut : ∀ n, IsTaut (W.M n)) (eq : S.N = relations r s t) (pos : S.g.Pos) (zero : r.e none = 0) (has : r.Has (S.g + Dir.two.by t + Dir.one.by s)) : IsSoft S := by
  intro g a ν near tiny δ d0
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt d0 (4 * (((F.r₂ + 1) * ((F.r₁ + 1) * (r.k + 1)) : ℕ) + 1))
  have pencil n (x : Products.Lat.Poly ι X H F.n₀ 1) (i : Dir) (e : F.dir i = x.deg) (θ) (j : ℕ) : Ends.IsPencil (W.Y n) (2 ^ j • F.deg (i.by θ) n) := by
    rw [← Summit.Near.Second.deg_nsmul, ← Pi.single_smul]; exact ⟨F.convex_deg .., _, _, W.divides_vertex ⟨i, 1, x, e⟩ _ n⟩
  let c n := F.deg (Dir.two.by t) n + (F.deg (Dir.one.by s) n + (r.u none).shift n)
  let e : Option (Option (Fin r.k)) → ι → Deg H := fun j => j.elim 0 (·.elim c fun j => c - (r.u (some j)).shift)
  have rows j : ∃ p : Products.Lat.Point, p.Pos ∧ F.Near p (F.deg S.g + e j) := by
    have top : F.Near (S.g + Dir.two.by t + Dir.one.by s) (F.deg S.g + c) := by
      simpa only [zero, add_zero, add_assoc] using! (F.near_deg S.g).near_add ((F.near_deg (Dir.two.by t)).near_add ((F.near_deg (Dir.one.by s)).near_add (r.u none).near))
    obtain _ | _ | j := j
    · exact ⟨_, pos, by simpa [e] using F.near_deg S.g⟩
    · exact ⟨_, has.1, top⟩
    choose p z sum using (exists_pos_add_of_lt' <| has.2 (some j) ·)
    refine ⟨p, z, (Products.Lat.Frame.Tiny.add top (Products.Lat.Frame.Tiny.neg (r.u (some j)).near)).congr fun n => ?_⟩
    rw [show S.g + _ + _ = r.e (some j) + p from funext fun i => by simpa [zero] using (sum i).symm]; simp [e, F.deg_add]; abel
  choose p z rows using rows
  filter_upwards [eventually_all.2 fun j => (List.finite_toSet [0, Dir.fast.by S.L.f]).eventually_all.2 fun x _ => (List.finite_toSet [0, Dir.slow.by 1]).eventually_all.2 fun y _ =>
    loss_near (W := W) (Products.Lat.Frame.Tiny.near_add (rows j) ((F.near_deg (x + y)).near_add near)) ((z j).add _) tiny η0] with n h cv u mem unit i
  have all x (m : x ∈ Ends.shifts r s t n) : ∃ j, e j n = x := by obtain rfl | rfl | ⟨j, rfl⟩ := m; exacts [⟨none, rfl⟩, ⟨some none, rfl⟩, ⟨some (some j), rfl⟩]
  have ends p x (m : x ∈ [0, F.deg p n]) : ∃ q ∈ [0, p], F.deg q n = x := List.mem_map.1 (by simpa [Products.Lat.Frame.deg] using m)
  have := (Ends.isTied_relations r s t n).generic (a := a n + F.deg S.g n) (b := a n + ν n + F.deg S.g n) (s := u) (taut n) (W.isTame.regular n) (.inl rfl)
    (pencil n F.fast .fast rfl S.L.f) (pencil n F.slow .slow rfl 1) (fun x m => by
      obtain ⟨j, rfl⟩ := all x m
      exact convex_of (h j 0 (by simp) 0 (by simp)).1 (by simp [show F.deg 0 n = 0 by simp [Products.Lat.Frame.deg]]; abel)) (convex_of cv) (fun x m y k w l => by
      obtain ⟨⟨j, rfl⟩, ⟨y, k', rfl⟩, w, l', rfl⟩ := And.intro (all x m) (And.intro (ends _ y k) (ends _ w l))
      exact le_of_eq_of_le (by simp only [Pi.add_apply, F.deg_add]; congr 1 <;> abel) ((h j y k' w l').2 cv u mem unit)) i
  rw [eq, show F.deg (S.far i) n = F.deg S.g n + 2 ^ i • (F.deg (Dir.fast.by S.L.f) n + F.deg (Dir.slow.by 1) n) by
    simp only [Site.far, F.deg_add, S.L.deg_up, F.deg_by]; push_cast; module, ← add_assoc, ← add_assoc, Site.unit, show (4 : ℝ) ^ i = (2 ^ i) ^ 2 by rw [pow_right_comm]; norm_num]
  have := W.pos n
  linear_combination ‹loss _ _ _ _ ≤ _› + (2 ^ i) ^ 2 * W.unit n * small

end FormsAsCovers.Summit.Prime.Interior
