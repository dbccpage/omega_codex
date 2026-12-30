import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.TranslationDirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.SiuInequality

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {P V : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} (Y : X.Over) (J : Site ↪ Site) {H : (convex P).Convex} {D D' w : P → ℝ} {s : X.self.Ring} {a b : Deg H} {r : ℝ}

def pullRing : X.self.Ring →+* Y.Ring := ((moveHom J).compLeft ℕ).comp (Diagonal.PartialClassEmbedding.ground Y)

def pullFn : X.self.Fn →+* Y.Fn := (moveHom J).comp (Diagonal.PartialClassEmbedding.groundFn Y).toRingHom

theorem fn_pullRing (s) : Y.fn (pullRing Y J s) = pullFn Y J (X.self.fn s) :=
  (Variety.move_mk ..).symm.trans (congrArg (move J) (Diagonal.PartialClassEmbedding.fn_ground Y s))

theorem exists_pull_eq (s) : ∃ g : 𝔖, pullRing Y J s = g • Diagonal.PartialClassEmbedding.ground Y s :=
  (Transport.exists_copy J (Set.countable_range (Diagonal.PartialClassEmbedding.ground Y s))).imp fun _ e => funext fun n => e _ ⟨n, rfl⟩

theorem pull_mem (m : s ∈ X.self.all.sec D) : pullRing Y J s ∈ Y.all.sec D := let ⟨g, e⟩ := exists_pull_eq Y J s; e ▸ Y.hasSwaps.copy g (Diagonal.PartialClassEmbedding.ground_mem Y m)

theorem pull_central (m : Diagonal.PartialClassEmbedding.ground Y s ∈ Subring.center _) : pullRing Y J s = Diagonal.PartialClassEmbedding.ground Y s :=
  let ⟨g, e⟩ := exists_pull_eq Y J s; e.trans (Y.hasSwaps.fix g ⟨_, m⟩)

def shift : Shift X.self Y id := ⟨(Hom.refl X).isPull, pullRing Y J, pull_mem Y J, fun {H H'} dom => by
  have cen := (Diagonal.PartialClassEmbedding.isProper_ground Y H).central
  obtain ⟨⟨y, chart, k⟩, n, l⟩ := And.intro (Diagonal.PartialClassEmbedding.exists_ground Y H.2) (Tests.Space.eventually_convex (-((d + 1) • ⟨_, dom⟩ : Deg H'))).exists
  choose _ z m e using k
  refine ⟨fun x => Set.mem_of_eq_of_mem (pull_central Y J (cen x)) (cen x), n, fun i => ⟨z i, Subring.mem_center_iff.2 fun s => funext fun n => ?_⟩, m, fun s k => ?_⟩
  · have := Subring.mem_center_iff.1 (y i).2 (Diagonal.PartialClassEmbedding.ground Y s)
    rw [← e, ← map_mul, ← map_mul] at this
    exact (UltraPower.map late Y.change.hom).injective (congrFun this n)
  refine (exists_sum_of_koszul (N := fun k => Y.all.sec (_ + k • H.1)) (Y.sec_le (neg_add_cancel_right ..).ge k) fun _ => koszul_of_isChart chart l).imp fun b ⟨o, q⟩ =>
    ⟨fun i => Y.sec_le (le_of_eq ?_) (o i), .trans (Finset.sum_congr rfl fun i _ => congrArg _ ((pull_central Y J (e i ▸ (y i).2)).trans (e i))) q⟩
  change n • H'.1 + -((d + 1) • H.1) + _ = n • H'.1 - H.1; module⟩

variable {Y} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] (ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V) {U U' : Submodule Y.Cᵐᵒᵖ V} {Z : Deg H → Submodule Y.Cᵐᵒᵖ V} {o : Prop}

abbrev onGround : X.self.Ring →+* Module.End Y.Cᵐᵒᵖ V := ρ.comp (Y.fn.comp (pullRing Y J))

def gen (U : Submodule Y.Cᵐᵒᵖ V) (D : P → ℝ) : Submodule Y.Cᵐᵒᵖ V := Rk.closure (⨆ s ∈ X.self.all.sec D, U.map (onGround J ρ s))

variable {J ρ}

theorem le_gen (m : s ∈ X.self.all.sec D) : U ≤ (gen J ρ U D).comap (onGround J ρ s) :=
  Submodule.map_le_iff_le_comap.1 (le_trans (le_iSup₂_of_le s m le_rfl) (Rk.le_closure _))

theorem gen_le (c : Rk.Closed U') (h : ∀ s ∈ X.self.all.sec D, U ≤ U'.comap (onGround J ρ s)) : gen J ρ U D ≤ U' :=
  c ((Rk.closure_left ..).trans (Rk.eq_zero (iSup₂_le fun s m => Submodule.map_le_iff_le_comap.2 (h s m))))

theorem gen_maps (h : ∀ t ∈ X.self.all.sec D, s * t ∈ X.self.all.sec D') : gen J ρ U D ≤ (gen J ρ U D').comap (onGround J ρ s) :=
  gen_le ((Rk.closed_closure _).comap _) fun t m v i => by simpa only [Submodule.mem_comap, (onGround J ρ).map_mul] using! le_gen (J := J) (ρ := ρ) (h t m) i

theorem gen_mono (l : D ≤ D') : gen J ρ U D ≤ gen J ρ U D' := gen_le (Rk.closed_closure _) fun _ m => le_gen (X.self.sec_le l m)

theorem broad_mul {t} (k : X.self.IsBroad w s) (m : t ∈ X.self.all.sec D) : t = 0 ∨ X.self.IsBroad (w + D) (s * t) :=
  Or.imp id (fun ⟨V, Q, q, l, m⟩ => k.mul ((IsBroad.of_mem q.1 (.inr ⟨V, Q, q, le_rfl, m⟩)).mono l)) m

theorem gen_broad (k : X.self.IsBroad w s) (c : IsConvex D') (e : w + D = D') : gen J ρ U D ≤ (gen J ρ U D').comap (onGround J ρ s) := gen_maps fun t m => by
  obtain rfl | k := broad_mul k m
  exacts [by simp, one_mul (s * t) ▸ k.mem c (by simp [e]) (X.self.all.one le_rfl)]

namespace IsImage
variable (h : IsImage ρ r Z o)
include h

theorem closed (c : Cvx a) : Rk.Closed (Z a) := let ⟨_, _, _, _, _, e⟩ := h; e a c ▸ Rk.closed_closure _

theorem gen_le (x : Cvx a) (y : Cvx b) (l : D ≤ (b - a).1) : gen J ρ (Z a) D ≤ Z b := Covers.gen_le (h.closed y) fun _ m => h.maps x y (Y.sec_le l (pull_mem Y J m))

theorem le_gen_of_step (am : IsAmple (Y.all.rich H) a) (c : Cvx b)
    (step : ∀ x > (0 : ℝ), ∀ a, IsAmple (Y.all.rich H) a → Z (a + (d + 1) • x • b) ≤ gen J ρ (Z (a + d • x • b)) ↑(x • b)) : Z (b + a) ≤ gen J ρ (Z a) b := by
  obtain ⟨n, k, z⟩ := (tendsto_natCast_atTop_atTop.eventually (((am.smul one_half_pos).eventually (d • b)).and (eventually_gt_atTop 0))).exists
  replace step := step _ (inv_pos.2 z)
  have eq := smul_inv_smul₀ z.ne' b
  replace c := c.smul (inv_pos.2 z).le
  generalize (n : ℝ)⁻¹ • b = e at step eq c
  subst eq
  suffices ∀ k : ℕ, Z ((k : ℝ) • e + a) ≤ gen J ρ (Z a) ↑((k : ℝ) • e) from this n
  intro i
  induction i with
  | zero => intro v m; simpa using le_gen (J := J) (ρ := ρ) (X.self.all.one le_rfl) m
  | succ i ih =>
    have := step ((i : ℝ) • e + a - d • e) (ample_of am one_half_pos ((c.smul i.cast_nonneg).add ((Cvx.of (a := (n : ℝ) • (1 / 2 : ℝ) • a - d • (n : ℝ) • e) k.2).smul (inv_pos.2 z).le)
      |>.congr (by match_scalars <;> field_simp <;> ring)) Y)
    rw [sub_add_cancel, show (i : ℝ) • e + a - d • e + (d + 1) • e = ((i + 1 : ℕ) : ℝ) • e + a by module] at this
    exact this.trans (Covers.gen_le (Rk.closed_closure _) fun s m => ih.trans (gen_maps fun t n => X.self.sec_le (le_of_eq (by push_cast; module)) (X.self.all.mul m n)))

theorem le_gen_of_ample (am : IsAmple (Y.all.rich H) a) (k : IsAmple (Y.all.rich H) b) : Z (b + a) ≤ gen J ρ (Z a) b := h.le_gen_of_step am (cvx k) fun x z a am => by
  obtain ⟨y, chart, m⟩ := Diagonal.PartialClassEmbedding.exists_ground Y (cvx (k.smul z))
  have := IsAmple.same (𝔸' := Transport.axesOf (k.smul z) y) (k.smul z) (Transport.noZero_axesOf _ chart)
  refine Rk.closed_closure _ (Rk.zero_trans (h.onto (𝔸 := Transport.axesOf (k.smul z) y) (cvx (k.smul z)) (cvx am)) (Rk.eq_zero (iSup_le fun i => ?_)))
  obtain ⟨n, s, m, e⟩ := m i
  rw [show Y.all.value ((Transport.axesOf (k.smul z) y).x i) = pullRing Y J s from (value_of (g := x • b) n).trans ((pull_central Y J (e ▸ (y i).2)).trans e).symm]
  exact Submodule.map_le_iff_le_comap.2 (le_gen m)

variable (J) in
theorem gen_eq (am : IsAmple (Y.all.rich H) a) (c : Cvx b) : gen J ρ (Z a) b = Z (b + a) := by
  refine (h.gen_le (cvx am) (c.add (cvx am)) (by simp)).antisymm (h.le_gen_of_step am c fun x z a old => ?_)
  replace c := c.smul z.le
  generalize x • b = e at c
  obtain ⟨a, am, rfl⟩ : ∃ v, IsAmple (Y.all.rich H) v ∧ v + v = a := ⟨_, old.smul one_half_pos, by module⟩
  rw [show a + a + (d + 1) • e = a + (d + 1) • e + a from add_right_comm ..]
  have up : IsAmple (Y.all.rich H) (a + (d + 1) • e) := am.add (c.smul (d + 1).cast_nonneg).nef
  refine (h.le_gen_of_ample (J := J) am up).trans (Covers.gen_le (Rk.closed_closure _) fun s m v i => ?_)
  obtain ⟨y, chart, mem, -⟩ := X.self.all.params c
  obtain ⟨t, n, rfl⟩ := exists_sum_of_koszul (N := fun k => X.self.all.sec (a.1 + k • e.1)) m fun _ => koszul_of_isChart chart (cvx am)
  rw [Submodule.mem_comap, map_sum, LinearMap.sum_apply]
  refine sum_mem fun k _ => ?_
  rw [Subring.mem_center_iff.1 (y k).2, map_mul]
  exact le_gen (mem k) (h.maps (cvx am) (((cvx am).add (cvx am)).add (c.smul d.cast_nonneg)).congr (Y.sec_le (le_of_eq (by push_cast; module)) (pull_mem Y J (n k))) i)

end IsImage

namespace Shows
variable {M : Y.Mod H} {h : Deg H} {η : ℝ} {Γ Ker : Deg H → Submodule Y.Cᵐᵒᵖ V} {Δ : Deg H → Prop} (S : Shows M h η ρ Γ Ker Δ) (x : IsAmple (Y.all.rich H) a) (y : IsAmple (Y.all.rich H) b)
include S x

theorem closed : Rk.Closed (Ker a) := S.ker x ▸ Rk.closed_closure _

theorem comap (plain : IsPlain M) : (Ker a).comap (S.e.val a) = (S.φ.app a).hom.ker := by
  have := plain.space (a + h)
  rw [S.ker x, ← Rk.closure_comap, Submodule.comap_map_eq_of_injective (S.injective (cvx x))]
  exact ((saturated_bot (M := M.obj (a + h))).comap _).closure_eq

include y

theorem maps {s} (m : s ∈ Y.all.sec ↑(b - a)) : Ker a ≤ (Ker b).comap (ρ (Y.fn s)) := by
  rw [S.ker x, S.ker y, ← Rk.closure_comap]
  exact Rk.closure_mono fun _ ⟨v, (i : S.φ.app a v = 0), e⟩ => ⟨_, (map_mul_apply S.φ v).trans (by rw [i, map_zero]), e ▸ S.e.comm m v⟩

theorem kills (plain : IsPlain M) (l : 0 ≤ (b - a).1) (z : Model.reach M (a + h) (b + h) 1 = 0) : Γ a ≤ Ker b := by
  have := plain.space (b + h)
  rw [S.top x, S.ker y]
  exact Rk.closure_mono fun _ ⟨v, e⟩ => ⟨mul S.T a b 1 v, (map_mul_apply S.φ v).trans (by rw [mul_twist]; exact congr($(eq_zero_of_reach z) _)), by simpa [S.e.comm (Y.all.one l)]⟩

omit y in
theorem mem_ker (plain : IsPlain M) (k : IsAmple (Y.all.rich H) b) (ex : ∀ 𝔸, Transport.Same (Y.all.axes H) 𝔸 → 𝔸.h = b → IsExactAt 𝔸 M (a + h)) :
    Γ a ⊓ ⨅ s ∈ X.self.all.sec b, (Ker (a + b)).comap (onGround J ρ s) ≤ Ker a := by
  obtain ⟨y, chart, m⟩ := Diagonal.PartialClassEmbedding.exists_ground Y (cvx k)
  replace ex := ex _ (IsAmple.same (𝔸' := Transport.axesOf k y) k (Transport.noZero_axesOf _ chart)) rfl
  rw [S.top x]
  refine S.closed x (bot_unique ((Rk.anti_right (Y' := (S.e.val a).range ⊓ ⨅ s ∈ X.self.all.sec b, (Ker (a + b)).comap (onGround J ρ s)) ?_).trans ((Rk.inf_inf ..).trans (by simp))))
  rintro _ ⟨⟨v, rfl⟩, all⟩
  refine (S.comap x plain).ge (ex.injective rfl (add_right_comm a h b) fun i => ?_)
  obtain ⟨n, s, m, e⟩ := m i
  replace e := (pull_central Y J (e ▸ (y i).2)).trans e
  have z : S.φ.app _ (mul S.T a (a + b) (y i) v) = 0 := (S.comap (x.add k.nef) plain).le (by
    rw [Submodule.mem_comap, S.e.comm (mem_step n a), ← e]; exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 all s) m)
  rwa [map_mul_apply S.φ, Over.mul, add_sub_cancel_left] at z

end Shows

end FormsAsCovers.Summit.Robustness.Covers
