import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.GeneralInterval
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RanksAlongLines
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.CoveredQuotients.GroundModuleConversion

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Set
open Transport.Frame (rowModuleFunctor)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Summit.Near (EvenSiteBaseChange)
open Products.Rough (HasLengths ex dm ex_mono constants sharp isSharp_sharp submoduleKoszulLength hilbert shift IsSlim convex_of convex_add convex_smul)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N K : ℕ} {η : ℝ}

open Diagonal.SheafComparison (Shape)
open Weak (Rows Degrees ample)
open GenericFibreTheory.Rational (Spaces)
open Ranks (IsRank IsFit)
open Summit.Model.Over (mem_step)

section
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand.Variety RamanujanBound RamanujanBound.Axes Transport Filter Topology MulOpposite Set
open QuaternionForms Matrix
variable {F : Type} [GaussianFoundations.Laurent.OpField F] {X₀ : Summit.Model P d} {Y₀ : X₀.Over} {H : (convex P).Convex} {G : Degrees H} {n : Deg H → ℕ} {a b v w : Deg H}

variable (Y₀ Y H) in
structure Pull where
  row : Deg H → Deg H
  ring : Y₀.Ring →+* Y.Ring
  mem {a b : Deg H} {s} : s ∈ Y₀.all.sec ↑(b - a) → ring s ∈ Y.all.sec ↑(row b - row a)
  up {a : Deg H} : ample H a → ample H (row a)

variable (f : Pull Y Y₀ H) (R : Rows F G n Y.all.sec) (good : ∀ {a}, ample H a → G a)

open Classical in
def Pull.rows : Rows F (ample H) (fun a => n (f.row a)) Y₀.all.sec where
  act a b s := if ample H a ∧ ample H b then R.act _ _ (f.ring s) else 0
  add m l := by split_ifs <;> simp [R.add (f.mem m) (f.mem l)]
  mul {a b c s t} g m l := by by_cases p : ample H a <;> by_cases q : ample H c <;> simp [p, q, g, R.mul (good (f.up g)) (f.mem m) (f.mem l)]
  off _ h := ite_eq_right h
  one _ := Y₀.all.one (by simp)

theorem Pull.act (p : ample H a) (q : ample H b) (s) : (f.rows R good).act a b s = R.act (f.row a) (f.row b) (f.ring s) := ite_eq_left ⟨p, q⟩

theorem Pull.dim_le : (f.rows R good).dim a ≤ R.dim (f.row a) := by unfold Rows.dim rows; dsimp only; split_ifs <;> simp [Mx.rk_nonneg]

variable {R} in
theorem Hall.weaken {x y} (k : Hall R a v x) (l : x ≤ y) : Hall R a v y := ⟨fun s m u => (k.unit s m u).trans (add_le_add le_rfl l),
  k.large.mono fun _ k _ _ _ n Ξ _ _ _ m p q => (k n Ξ m p q).imp fun _ => .imp_right (·.trans (add_le_add le_rfl l))⟩

variable {R} in
theorem hall_near (k : ∀ {a v : Deg H} {ω}, ample H a → IsConvex v.1 → 0 ≤ ω → Hall R a v ω) ⦃a⦄ (g : IsAmple (Y.all.rich H) a) (ω) (p : ω > 0) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Icc (-δ) δ, ∀ θ ∈ Ioc 0 δ, Hall R (a + x • Tests.Space.polar H) (θ • Tests.Space.polar H) ω := by
  obtain ⟨δ, low, z⟩ := (((ample H).down (ample_of g)).and self_mem_nhdsWithin).exists
  refine ⟨δ, z, fun x m θ i => k ?_ (Divisors.smul_mem i.1.le H.2) p.le⟩
  convert (ample H).add (v := (x + δ) • Tests.Space.polar H) low (Divisors.smul_mem (by linarith [m.1]) H.2) using 1; rw [Summit.Model.Over.lower]; module

theorem Pull.smul {s} {γ : 𝔖} (h : R.act (f.row a) (f.row b) (f.ring (γ • s)) = GaussianFoundations.TestsBoundedBy.spare γ • R.act _ _ (f.ring s)) :
    (f.rows R good).act a b (γ • s) = GaussianFoundations.TestsBoundedBy.spare γ • (f.rows R good).act a b s := by unfold rows; dsimp only; split_ifs <;> simp [h]

theorem Pull.const {s} {x : F} (h : R.act (f.row a) (f.row a) (f.ring s) = x • R.act _ _ 1) : (f.rows R good).act a a s = x • (f.rows R good).act a a 1 := by
  unfold rows; dsimp only; split_ifs <;> simp [h]

theorem Pull.hall {ω} (k : Hall R (f.row a) w ω) (g : ample H a) (c : IsConvex v.1) (e : f.row a + w = f.row (a + v))
    (fixed : ∃ x > (0 : ℝ), ∀ ε > 0, ∀ (ι : Type) (s : ι → Y₀.Ring), Weak.NearlyFixed H ε s → Weak.NearlyFixed H (x * ε) (f.ring <| s ·))
    (le : ∀ (ι : Type) [Fintype ι] (s : ι → Y₀.Ring), ∀ Λ > 0, excess Y₀.C Λ (range (Y₀.fn <| s ·)) ∅ ≤ excess Y.C Λ (range fun i => Y.fn (f.ring (s i))) ∅) :
    Hall (f.rows R good) a v ω := by
  have q := (ample H).add g c
  have mem {s} (m : s ∈ Y₀.all.sec v) : f.ring s ∈ Y.all.sec w := by simpa only [← e, add_sub_cancel_left] using f.mem (mem_step m a)
  obtain ⟨x, x0, fixed⟩ := fixed
  refine ⟨fun s m u => ?_, ?_⟩
  · rw [Rows.dim, f.act R good g g, f.act R good g q, map_one]
    exact (congrArg (fun b => _ ≤ Mx.rk (R.act (f.row a) b (f.ring s)) + ω) e).mp (k.unit _ (mem m) (u.map _))
  have lim : Tendsto (x * ·) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul x0 (tendsto_id (x := 𝓝[>] (0 : ℝ)))
  filter_upwards [lim.eventually k.large, self_mem_nhdsWithin] with ε k p ι _ s near Ξ Z Λ ρ m z l
  refine (k (fixed ε p ι s near) Ξ (mem <| m ·) z l).imp fun c => .imp_right fun l => ?_
  simp only [f.act R good g g, f.act R good g q, map_one]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (le ι s Λ z) _) (Mx.rk_nonneg _)).trans (l.trans_eq
    (congrArg (fun b => Mx.rk ((∑ i, MulOpposite.op (ev (c i)) • R.act (f.row a) b (f.ring (s i))) * Ξ.map od) + ω) e))

end

section
variable {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {D : Set (P → ℝ)} {h : Deg H} {B : ℝ} {M : GrMod (Y.all.deg H) (Spaces 𝕋.base.Cᵐᵒᵖ)}

variable (N h B M) in
def HasFreeCover : Prop := ∃ (Γ : Bed H 𝕋) (M' ι : _) (p : M' ⟶ (rowModuleFunctor _ _).obj M), Γ.IsFree ∧ Γ.R.IsRowMatrixModel M' ι ∧ (∀ x ∈ Icc (1 : ℝ) N, Γ.R.dim (x • h) ≤ B) ∧ ∀ a, QuaternionForms.Rk ⊤ (p.app a).hom.range = 0

variable (N η D h B M) in
structure IsFree : Prop where
  bed : HasFreeCover N h B M
  flaw : ∃ 𝔸, Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = h ∧ ∀ n ∈ Icc 1 N, Ranks.koszulHomologyLength₃ 𝔸 M (n • h) ≤ η
  kills ⦃g : Deg H⦄ : g.1 ∈ D → ∀ a b, M.act a b (Y.all.of g 1) = 0

instance : Nonempty (Bed H 𝕋) := by
  have R : Rows 𝕋.base.C (ample H) (fun _ => 0) Y.all.sec := ⟨fun _ _ _ => 0, by simp, by simp, by simp, fun _ => Y.all.one (by simp)⟩
  have z (A : Matrix (Fin 0) (Fin 0) 𝕋.base.C) : QuaternionForms.Mx.rk A = 0 := by simp [Subsingleton.elim A 0]
  exact ⟨⟨R, fun _ _ => Subsingleton.elim .., fun _ _ => Subsingleton.elim ..,
    hall_near (R := R) fun _ _ p => ⟨fun _ _ _ => by simpa [Rows.dim, z], .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨0, zero_mem _, by simpa [z]⟩⟩, id⟩⟩

theorem IsFree.mono (f : IsFree N η D h B M) (l : K ≤ N) : IsFree K η D h B M :=
  let ⟨Γ, M', ι, p, a, b, c, e⟩ := f.bed; let ⟨𝔸, s, x, y⟩ := f.flaw
  ⟨⟨Γ, M', ι, p, a, b, fun x m => c x ⟨m.1, m.2.trans (Nat.cast_le.2 l)⟩, e⟩, ⟨𝔸, s, x, fun n m => y n ⟨m.1, m.2.trans l⟩⟩, f.kills⟩

theorem Bed.grows {Γ : Bed H 𝕋} {M' ι} (p : M' ⟶ (rowModuleFunctor _ _).obj M) (free : Γ.IsFree) (of : Γ.R.IsRowMatrixModel M' ι) (onto : ∀ a, QuaternionForms.Rk ⊤ (p.app a).hom.range = 0) (am : IsAmple (Y.all.rich H) h)
    (pos : 0 ≤ h.1) : Diagonal.SheafComparison.Grows M h (fun θ => Y.all.of (θ • h) 1) Γ.R.dim := fun x x0 => by
  have fin {a} (g : ample H a) : Products.Rough.Finite' 𝕋.base.C (M'.obj a) := ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(QuaternionForms.Rk.map_left (ι a) ⊤ ⊥).symm.trans_ne (QuaternionForms.Rk.ne_top _ _),
    (of.shows (Γ.good g)).ker.trans_ne ENNReal.zero_ne_top⟩) (QuaternionForms.Rk.triangle ⊤ (ι a).ker ⊥)⟩
  have dim {a} (g : ample H a) : dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M'.obj a)) = Γ.R.dim a := (Summit.Model.reach_one ..).symm.trans (of.reach (Γ.good g) (Γ.good g) (Γ.R.one a))
  have g := ample_of (am.smul x0); have := fin g
  have null a : ex ⊤ (.map (p.app a).hom ⊤) = 0 := by rw [Submodule.map_top]; exact congrArg ENNReal.toReal (onto a)
  refine ⟨?_, fun θ θ0 => ?_⟩ <;> rw [← Products.Rough.length_top_rowModule]
  · exact (Products.Rough.ex_triangle ..).trans ((add_le_of_nonpos_left (null _).le).trans ((ex_mono le_rfl (Submodule.map_bot _).le).trans ((Products.Rough.ex_map_le ..).trans_eq (dim g))))
  have c := convex_smul am.nef θ0.le; have q := (ample H).add g c; have := fin q
  have one : 1 ∈ Y.all.sec ↑(θ • h) := Y.all.one (smul_nonneg θ0.le pos)
  have k := (free g c).unit 1 one isUnit_one
  rw [← of.reach (Γ.good g) (Γ.good q) (mem_step one _)] at k
  change _ ≤ dm (M'.act _ _ _).hom.range + _ at k
  rw [add_sub_cancel_left] at k
  let U := (M'.act (x • h) (x • h + θ • h) (Y.all.of (θ • h) 1)).hom.range
  let V := (((rowModuleFunctor _ _).obj M).act (x • h) (x • h + θ • h) (Y.all.of (θ • h) 1)).hom.range
  have h₁ : ex (.map (p.app _).hom ⊤) V ≤ ex ⊤ U := (ex_mono le_rfl (by rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, (Products.Rough.hom_act p _ v).symm⟩)).trans (Products.Rough.ex_map_le (p.app _).hom ⊤ U)
  have h₂ : dm V = rank (M.act _ _ (Y.all.of (θ • h) 1)) := (Products.Rough.length_top_subtype _).symm.trans
    ((congrArg ENNReal.toReal (Transport.Frame.erank_points (M.act (x • h) (x • h + θ • h) _))).trans (ENNReal.toReal_ofReal (by simp)))
  linarith only [k, h₁, h₂, dim q, null (x • h + θ • h), Products.Rough.ex_triangle ⊤ (.map (p.app _).hom ⊤) V, Products.Rough.ex_of_le (le_top (a := U)), Products.Rough.ex_of_le (le_top (a := V))]

theorem IsFree.twist (f : IsFree N η D h B M) (cv : IsConvex h.1) {k : ℕ} (l : K + k ≤ N) : IsFree K η D h B (M.twist (k • h)) := by
  obtain ⟨⟨Γ, M', ι, p, free, of, bdd, onto⟩, ⟨𝔸, s, rfl, reg⟩, kills⟩ := f
  let f : Pull Y Y H := ⟨(· + k • 𝔸.h), .id _, (mem_shift · _), (ample_ray · cv k)⟩
  have hall {a v : Deg H} {ω} (g : ample H a) (c : IsConvex v.1) (p : 0 ≤ ω) := f.hall Γ.R Γ.good ((free (f.up g) c).weaken p) g c (add_right_comm ..)
    ⟨1, one_pos, fun _ _ _ _ => by simp [f]⟩ fun _ _ _ _ _ => le_rfl
  refine ⟨⟨⟨f.rows Γ.R Γ.good, fun γ m => f.smul _ _ (Γ.smul γ (f.mem m)), fun _ _ => f.const _ _ (Γ.const ..), hall_near hall, id⟩, _, (ι <| f.row ·), (GrMod.twistF _ _ _).map p,
    fun _ _ g c => hall g c le_rfl, ⟨fun g => f.act Γ.R Γ.good g g 1 ▸ of.shows (Γ.good (f.up g)), fun p q m v => ?_⟩, fun x m => ?_, fun _ => onto _⟩, ⟨𝔸, s, rfl, fun n m => ?_⟩, fun _ m _ _ => kills m ..⟩
  · have := of.comm (Γ.good (f.up p)) (Γ.good (f.up q)) (f.mem m) v
    rwa [← f.act Γ.R Γ.good p q, add_sub_add_right_eq_sub] at this
  · refine (f.dim_le Γ.R Γ.good).trans (le_of_eq_of_le (congrArg _ ?_) (bdd (x + k) ⟨le_add_of_le_of_nonneg m.1 k.cast_nonneg, by grw [m.2]; exact_mod_cast l⟩))
    dsimp only [f]; module
  rw [← Products.Rough.koszulDefect_top_rowModule, gradedPoints_obj_twist]
  exact (Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans_le (Products.Rough.koszulDefect_top_rowModule.trans_le (add_smul n k 𝔸.h ▸ reg _ ⟨le_add_right m.1, by have := m.2; omega⟩))

end

theorem eventually_shape (d K : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {𝕋 : EvenSiteBaseChange Y} {D h B η M}, IsAmple (Y.all.rich H) h → 0 ≤ h.1 → 0 ≤ η →
    IsFree (𝕋 := 𝕋) N η D h B M → ∃ p, Shape h K (N * η) M p := by
  obtain ⟨n, bare⟩ := (Ranks.exists_bare d K).exists
  filter_upwards [eventually_ge_atTop (n + K)] with N l P _ X Y H 𝕋 D h B η M am pos z f
  obtain ⟨⟨Γ, M', ι, p, free, of, -, onto⟩, ⟨𝔸, s, e, reg⟩, -⟩ := f
  obtain ⟨Q, q⟩ := bare (stage 𝕋 am (kind Y H ∅)) 𝔸 e M
  exact (((Γ.grows p free of onto am pos).rounds (l := stage 𝕋 am _) q fun j x y => reg j ⟨x, y.trans l⟩).shape (F := Y.all) (by positivity)).imp fun _ s =>
    s.mono le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_self_add.trans l)) z)

variable {ι : Type} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange X.self} {h : ∀ i, Deg (H i)} {am : ∀ i, IsAmple (X.self.all.rich (H i)) (h i)}
  {D : ι → Set (P → ℝ)} {t : ∀ i, Test (H i)} {c : ℝ} {σ τ : Ground H 𝕋 → ℝ}

variable (𝒰 N am D t c σ τ) in
structure Governs : Prop where
  left : IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (kind _ (H i) ∅)) N σ
  right : IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (kind _ (H i) ∅)) N τ
  cancel ⦃M : Ground H 𝕋⦄ ⦃B η⦄ : 0 < η → (∀ᶠ i in 𝒰, IsFree N η (D i) (h i) B (M i)) → |σ M + τ M| ≤ N * η
  shape ⦃M : Ground H 𝕋⦄ ⦃B η⦄ : 0 < η → (∀ᶠ i in 𝒰, IsFree N η (D i) (h i) B (M i)) → ∀ᶠ i in 𝒰, ∀ ⦃p⦄, Shape (h i) N η (M i) p → |σ M - t i p| ≤ c * η

theorem Governs.mono (g : Governs N 𝒰 am D t c σ τ) (l : N ≤ K) : Governs K 𝒰 am D t c σ τ := by
  have up {σ} (r : IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (kind _ (H i) ∅)) N σ) : IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (kind _ (H i) ∅)) K σ := by
    simpa only [one_mul] using isRank_mul (c := 1) r zero_le_one l (by simpa)
  exact ⟨up g.1, up g.2, fun _ _ _ p f => (g.cancel p (f.mono fun _ f => f.mono l)).trans (by gcongr),
    fun _ _ _ p f => (g.shape p (f.mono fun _ f => f.mono l)).mono fun _ k _ s => k (s.mono l le_rfl)⟩

theorem Governs.twist [NeZero d] {k : ℕ} (g : Governs N 𝒰 am D (fun i => t i ∘ₗ shift (-(k • h i))) c σ τ) :
    Governs (N + k) 𝒰 am D t c (fun M => σ fun i => (M i).twist (k • h i)) fun M : Ground H 𝕋 => τ fun i => (M i).twist (k • h i) :=
  ⟨isRank_twist g.1 _ k le_rfl, isRank_twist g.2 _ k le_rfl, fun _ _ _ p f => (g.cancel p (f.mono fun i f => f.twist (am i).nef le_rfl)).trans (by gcongr; exact le_self_add),
    fun _ _ _ p f => (g.shape p (f.mono fun i f => f.twist (am i).nef le_rfl)).mono fun i l q s =>
      le_of_eq_of_le (congrArg (|_ - t i ·|) (funext fun a => congrArg q (neg_add_cancel_right a _).symm)) (l (s.twist (am i).nef k le_rfl))⟩

set_option maxHeartbeats 800000 in
theorem eventually_governs [NeZero d] {C : ℝ} {z : Fin (d + 1) → ℂ} (one : 1 ≤ C) (sum : ∑ n, z n = 1)
    (all : ∀ (i : Transport.Frame.Case d) (h : i.G), IsAmple i.A h → ∃ σ : Stability (i.𝔸.Mod i.c.R), Transport.Frame.IsSharp i.A h C z σ) {o} (w : Rounds d C z o) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange X.self} {h : ∀ i, Deg (H i)}
    [∀ i, Fact (X.IsBig (H i))] {σ : ∀ i, Stability ((𝕋 i).base.flat.Cx (H i))} (f : ∀ i, Transport.Frame.IsSharp ((𝕋 i).base.flat.all.rich (H i)) (h i) C z (σ i))
    {D : ι → Set (P → ℝ)} {t b ρ ρ'} rank rank', letI μ ρ rank : ModuleRankFunction 𝒰 (fun i => (𝕋 i).base.flat) H := ⟨(f · |>.ample), fun i => kind _ (H i) (D i), n, ρ, rank, fun _ => rfl⟩
    (μ ρ rank).Reads C o σ t → (μ ρ' rank').Reads C o σ (-t) →
    (∀ᶠ i in 𝒰, (∃ δ > (0 : ℝ), δ • (H i).1 ≤ (h i).1) ∧ AreSmall X.self (D i) ((N : ℝ)⁻¹ • h i) ∧ Diagonal.SheafComparison.HasNorm X (t i) (h i) b) →
      Governs (𝕋 := 𝕋) (h := h) N 𝒰 (f · |>.ample) D t (N * (1 + b)) (μ ρ rank).final (μ ρ' rank').final := by
  obtain ⟨K, c, c0, same⟩ := Diagonal.SheafComparison.exists_converted d
  obtain ⟨k, main, k0⟩ := ((w.true one sum all n K).and (eventually_gt_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (2 * k + K + (d + 1)), tendsto_natCast_atTop_atTop.eventually_ge_atTop (c * k),
    eventually_ge_atTop (last d n + (3 * n ^ 2 + 4 * reward d n) + 1 + (d + 1))] with N l₀ l₁ l₂ P ι _ X 𝒰 H 𝕋 h big σ f D t b ρ ρ' rank rank' rows rows' good
  have am i : IsAmple (X.self.all.rich (H i)) (h i) := (f i).ample
  have pos : ∀ᶠ i in 𝒰, 0 ≤ (h i).1 := good.mono fun i ⟨⟨_, p, l⟩, _⟩ => ((big i).out.smul p).nonneg.trans l
  have key {M : Ground H 𝕋} {B η} (p : 0 < η) (free : ∀ᶠ i in 𝒰, IsFree N η (D i) (h i) B (M i)) : ∃ Γ : ∀ i, Bed (H i) (𝕋 i), IsUniform 𝒰 h k Γ ∧
      ∀ᶠ i in 𝒰, (Γ i).IsFree ∧ Covers (Γ i) (D i) (h i) k η (M i) ∧ ∀ n ∈ Icc 1 k, len ((M i).obj (n • h i)) + η ≤ B + η := by
    replace free := free.mono fun _ f => f.mono (K := k) (by omega)
    choose! Γ spec using fun i (f : IsFree k η (D i) (h i) B (M i)) => f.bed
    refine ⟨Γ, ⟨B, fun ω z => eventually_mem_nhdsWithin.mono fun θ (q : 0 < θ) => free.mono fun i f x m => ?_⟩, (free.and (good.and pos)).mono fun i ⟨f, s, pos⟩ => ?_⟩ <;>
      obtain ⟨M', j, u, hall, of, bdd, onto⟩ := spec i f
    · exact ⟨bdd x m, (hall (ample_of ((am i).smul (one_pos.trans_le m.1))) (convex_smul (am i).nef q.le)).weaken z.le⟩
    refine ⟨hall, ⟨⟨M', j, u, of, fun _ _ => (onto _).trans_le zero_le⟩, f.flaw.imp fun _ => And.right, small_of_le s.2.1 (am i).nef (inv_anti₀ (Nat.cast_pos.2 k0) (Nat.cast_le.2 (by omega))),
      fun _ m _ _ => f.kills m ..⟩, fun n m => add_le_add_left ?_ _⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact ((Γ i).grows u hall of onto (am i) pos n (Nat.cast_pos.2 m.1)).1.trans (bdd _ ⟨Nat.one_le_cast.2 m.1, Nat.cast_le.2 m.2⟩)
  have two : (2 * k : ℝ) ≤ N := mod_cast (by omega : 2 * k ≤ N)
  refine ⟨ModuleRankFunction.isRank_final _ am _ l₂, ModuleRankFunction.isRank_final _ am _ l₂, fun M B η p free => ?_, fun M B η p free => ?_⟩ <;> obtain ⟨Γ, uniform, cover⟩ := key p free <;>
    obtain ⟨Q, -, near, link, -⟩ := main f (M := M) (good.mono fun _ => And.left) p uniform (cover.mono fun _ => And.right)
  · obtain ⟨i, x, y⟩ := ((near rank (.of_forall fun _ => le_rfl) rows).and (near rank' (.of_forall fun _ => le_rfl) rows')).exists
    change |_ - -value (t i) (Q i)| ≤ _ at y
    rw [abs_le] at x y ⊢
    constructor <;> linarith only [x, y, mul_le_mul_of_nonneg_right two p.le]
  filter_upwards [near rank (.of_forall fun _ => le_rfl) rows, link, cover, good, pos] with i near link cover ⟨_, _, norm⟩ pos q s
  have := same (am i) pos cover.1 link le_rfl ((s.twist (am i).nef (d + 1) (K' := K) (by omega)).mono le_rfl (le_mul_of_one_le_left p.le (Nat.one_le_cast.2 k0))) norm
  grw [← mul_assoc c, l₁, abs_sub_comm] at this; swap; exact norm.1
  exact ((abs_sub_le ..).trans (add_le_add near this)).trans (by linarith only [mul_le_mul_of_nonneg_right two p.le, mul_nonneg k.cast_nonneg p.le])

theorem hasNorm_shift [NeZero d] {H : (convex P).Convex} {t : Test H} {h b} (n : Diagonal.SheafComparison.HasNorm X t h b) (nef : h ∈ (X.self.all.rich H).nef) (k : ℕ) :
    Diagonal.SheafComparison.HasNorm X (t ∘ₗ shift (-(k • h))) h (b * cost d k) := ⟨mul_nonneg n.1 (cost_twist_constant_pos ..).le, fun R _ _ _ Q thick => by
  have := n.2 _ (thick.twist nef (-k))
  rw [show (-k : ℝ) • h = -(k • h) by module] at this
  exact le_of_eq_of_le (congrArg (|t ·|) (funext fun _ => (Transport.Frame.chi_shift ..).symm))
    (this.trans ((mul_le_mul_of_nonneg_left (size_tw nef (dom_nsmul nef k).2 Q) n.1).trans_eq (mul_assoc ..).symm))⟩

set_option maxHeartbeats 800000 in
theorem final_governs (d n k : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange X.self}
    {h : ∀ i, Deg (H i)} [∀ i, Fact (X.IsBig (H i))] {am : ∀ i, IsAmple ((𝕋 i).base.flat.all.rich (H i)) (h i)} {D : ι → Set (P → ℝ)} {t : ∀ i, Test (H i)} {b σ τ},
    IsFinal (𝕋 := 𝕋) (g := h) 𝒰 n k am D t σ → IsFinal (𝕋 := 𝕋) (g := h) 𝒰 n k am D (-t) τ →
    (∀ᶠ i in 𝒰, (∃ δ > (0 : ℝ), δ • (H i).1 ≤ (h i).1) ∧ AreSmall X.self (D i) ((N : ℝ)⁻¹ • h i) ∧ Diagonal.SheafComparison.HasNorm X (t i) (h i) b) →
      Governs (𝕋 := 𝕋) (h := h) N 𝒰 am D t (N * (1 + b)) σ τ := by
  let c := constants d
  obtain ⟨a, same⟩ := Nat.exists_eq_add_of_lt (Products.Rough.exists_near d (d + 2)).choose_spec.1
  have w : Rounds d c.C₀ c.z c.o := fun K => (exists_rounding_isClose (d := d) (C₀ := c.C₀) (Nat.le_add_right d a) c.two c.one.2 c.b c.N K).mono fun _ l _ _ _ _ _ _ _ f => l f (same ▸ c.window f)
  obtain ⟨j, main, j0⟩ := ((eventually_governs c.one.1 c.sum c.all w n).and (eventually_gt_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (j + k), tendsto_natCast_atTop_atTop.eventually_ge_atTop (j * cost d k)] with N l₀ l₁ P ι _ X 𝒰 H 𝕋 h _ am D t b σ τ x y good
  obtain ⟨⟨ρ, rank, rows, rfl⟩, ρ', rank', rows', rfl⟩ := And.intro x y
  have le : (j : ℝ) ≤ N := Nat.cast_le.2 (le_self_add.trans l₀)
  have g := (main (𝕋 := 𝕋) (h := h) (σ := (sharp <| am ·)) (isSharp_sharp <| am ·) (D := D) (t := fun i => t i ∘ₗ shift (-(k • h i))) rank rank' rows rows' (good.mono fun i => .imp_right
    (.imp (small_of_le · (am i).nef (inv_anti₀ (Nat.cast_pos.2 j0) le)) (hasNorm_shift · (am i).nef k)))).twist.mono l₀
  exact ⟨g.1, g.2, g.3, fun M B η p f => ((g.shape p f).and good).mono fun i l q s => (l.1 s).trans
    (mul_le_mul_of_nonneg_right (by linarith only [le, mul_le_mul_of_nonneg_right l₁ l.2.2.2.1]) p.le)⟩

end FormsAsCovers.Summit.Robustness.Values
