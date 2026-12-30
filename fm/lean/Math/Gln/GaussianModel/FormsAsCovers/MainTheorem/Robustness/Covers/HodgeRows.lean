import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.KernelCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.ThickLatticeImages
import Gln.GaussianModel.FormsAsCovers.Sheaf.Growth.ProductMatching

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {P V : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {g : Degrees X H} {a a' z : Deg H} {t b b' y k m θ ε : ℝ} {c : Numbers}

variable (g) in
structure Ray where
  (Q Z w : Deg H)
  cQ : Cvx Q
  cZ : Cvx Z
  ample : IsAmple (X.self.all.rich H) w
  nonneg : 0 ≤ Q.1 ∧ 0 ≤ Z.1 ∧ 0 ≤ w.1
  eq : g.u = Q + Z + w
  grows : ∃ U, IsConvex U ∧ X.vol U < X.vol (U + Q.1)

namespace Ray
variable (r : Ray g)

abbrev row (t b : ℝ) : Deg H := t • r.Q + (b • r.Z + r.w)

theorem pos (t b y : ℝ) (e : t • r.Q + b • r.Z + y • r.w = a) (t0 : 0 ≤ t := by linarith) (b0 : 0 ≤ b := by linarith) (y0 : 0 ≤ y := by linarith) : Cvx a ∧ 0 ≤ a.1 :=
  e ▸ ⟨((r.cQ.smul t0).add (r.cZ.smul b0)).add ((cvx r.ample).smul y0), add_nonneg (add_nonneg (smul_nonneg t0 r.nonneg.1) (smul_nonneg b0 r.nonneg.2.1)) (smul_nonneg y0 r.nonneg.2.2)⟩

theorem _root_.FormsAsCovers.Summit.Robustness.Covers.sec_neg {Q : P → ℝ} (cQ : IsConvex Q) (grows : ∃ U, IsConvex U ∧ X.vol U < X.vol (U + Q)) (neg : t < 0) {s} :
    s ∈ X.self.all.sec (t • Q) → s = 0 := (Or.resolve_right · fun ⟨V, _, near, l, _⟩ => by
  obtain ⟨U, cv, lt⟩ := grows
  have z := inv_pos.2 (neg_pos.2 neg)
  have x := Divisors.add_mem cv cQ; have y := Divisors.smul_mem z.le near.1
  obtain ⟨s, m, u, -⟩ := Free.exists_scalar X.self y
  refine lt.not_ge ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (Free.vol_nonneg X cv), ← Free.Rk_Γ X.self cv, ← Free.Rk_Γ X.self x,
    ← Rk.map_eq ((Module.End.isUnit_iff _).1 (u.map (Free.op X.self))).1, Submodule.map_bot]
  refine Rk.mono_left ((Free.map_Γ_le m _).trans (Free.Γ_mono ?_))
  grw [l, smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ neg.ne]; simp)

structure Kills (T : ℝ) (𝒵 : Set (P → ℝ)) (z : Deg H) : Prop where
  mem : z.1 ∈ 𝒵
  nonneg : 0 ≤ z.1
  small : In T r.Z z

end Ray

def Numbers.step (c : Numbers) (d : ℕ) : ℝ := min (c.T / 2) (c.η / (2 * ((c.m + c.m') * (2 * c.K + 1) ^ d)))

theorem Numbers.step_spec (c : Numbers) (d) : 0 < c.step d ∧ c.step d ≤ c.T / 2 ∧ (c.m + c.m') * (2 * c.K + 1) ^ d * (2 * c.step d) ≤ c.η := by
  have := c.m0; have := c.m'0; have := c.K0; have := c.η0
  exact ⟨lt_min (half_pos c.mem.1) (by positivity), min_le_left .., le_trans (le_of_eq (by rw [step]; ring)) ((le_div_iff₀ (by positivity)).1 (min_le_right (c.T / 2) _ : c.step d ≤ _))⟩

theorem IsImage.slow [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} {Z o} (h : IsImage (H := H) ρ (m / X.vol g.u) Z o) (i : m ∈ Set.Ioc 0 (c.m + c.m'))
    (x : Cvx a) (top : Cvx (k • g.u - a)) (up : Cvx (a' - a) ∧ 0 ≤ (a' - a).1) (near : Cvx (θ • g.u - (a' - a))) (mem : θ ∈ Set.Icc 0 k) :
    Z a ≤ Z a' ∧ Rk (Z a') (Z a) ≤ .ofReal ((c.m + c.m') * (2 * k + 1) ^ d * θ) := by
  have y : Cvx a' := (x.add up.1).congr
  have := vol_pos g.big g.ample; have := i.1; have := mem.1; have := mem.1.trans mem.2
  refine (h.grows x y (sub_nonneg.1 up.2)).imp_right (le_trans · (ENNReal.ofReal_le_ofReal ?_))
  grw [vol_le X y (b := a + θ • g.u) near.congr, vol_lipschitz X x g.cu top mem, ← i.2]
  exact le_of_eq (by field_simp; ring)

namespace Level
variable {𝒵 : Set (P → ℝ)} {M : Bool → Y.Mod H} {R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)} (S : Level g c (c.step d) 𝒵 R Y' 0 (26 * c.range d) c.ω) (r : Ray g) (j : Bool)

theorem size (x : Cvx a) (z : 0 ≤ k) (top : Cvx (k • g.u - a)) : Rk (S.Γ a) ⊥ ≤ .ofReal (c.m * k ^ d) := by
  have := vol_pos g.big g.ample; have := c.m0
  grw [(S.free.len x).1, vol_le X x top, Submodule.coe_smul, X.vol_smul g.cu z]; exact le_of_eq (by field_simp)

theorem graph (w : InConvexDegreeRange (c.T / 4) g.u (c.K + 2) g.p a) (h : Exact.projectionDefect (V := fun j => (M j).obj (a + g.h)) Rk j (R (a + g.h)) ≤ .ofReal ε) :
    Rk (S.Γ a) (S.Rel a ⊔ S.Ker j a) ≤ .ofReal ε + 2 * .ofReal c.η ∧ Rk (S.Rel a ⊓ S.Ker j a) (S.Ker (!j) a) ≤ .ofReal ε + 3 * .ofReal c.η := by
  have onto := S.links.onto j w
  rw [← Rk.map_map, Submodule.map_top, LinearMap.range_eq_top.2 (Function.surjective_eval (β := fun j => (M j).obj _) j)] at onto
  change Rk ⊤ ((R _).map ((proj M j).app (a + g.h)).hom) + Rk (R _ ⊓ ((proj M j).app (a + g.h)).hom.ker) ⊥ ≤ _ at h
  refine ⟨onto.trans (add_le_add (le_self_add.trans h) le_rfl), ?_⟩
  have len := S.links.len a
  rw [show S.Ker true a ⊓ S.Ker false a = S.Ker j a ⊓ S.Ker (!j) a by cases j <;> simp [inf_comm], Rk.inf_right, ← Rk.map_add_ker ((proj M j).app _).hom] at len
  have low := ((ENNReal.toReal_le_toReal (S.bounded j _) ((S.deep j).finite _)).1 (S.dim j (a + g.h)).ge).trans (((S.side j).shows.len (ample_of g.ample c.quarter w.low Y')).2 w)
  refine (ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Rk.mono (S.links.le a) bot_le).trans
    (S.free.len (cvx (ample_of g.ample c.quarter w.low Y'))).1))).1 (len.trans ?_)
  grw [(Rk.mono_left le_top).trans low, Rk.triangle (S.Γ a) (S.Rel a ⊔ S.Ker j a), Rk.sup_self, onto, ← h]
  exact le_of_eq (by ring)

structure Good (c : Numbers) (t b : ℝ) : Prop where
  half : c.T ≤ 1 / 2
  one : 1 ≤ c.K
  fibre : 2 * c.T ≤ t ∧ t ≤ c.K
  base : 2 * c.T ≤ b ∧ b ≤ c.K

theorem Good.win : Good c t b → InConvexDegreeRange (c.T / 4) g.u (c.K + 2) g.p (r.row t b) | ⟨_, _, ⟨_, _⟩, _, _⟩ => have := c.mem.1
  ⟨(r.pos (t - c.T / 4) (b - c.T / 4) (1 - c.T / 4) (by rw [r.eq]; module)).1, ((g.le.smul (x := c.K + 2) (by linarith)).add (r.pos (c.K + 2 - t) (c.K + 2 - b) (c.K + 1) rfl).1).congr (by rw [r.eq]; module)⟩

theorem ker_mono (x : IsAmple (Y'.all.rich H) a) (up : Cvx (a' - a) ∧ 0 ≤ (a' - a).1) : S.Ker j a ≤ S.Ker j a' := fun v m => by
  simpa using (S.side j).shows.maps x (ample_of x one_pos up.1.congr Y') (Y'.all.one up.2) m

variable (h : Good c t b)
include h

theorem image_le : (S.side j).Z (r.row t b - c.T • g.u) ≤ S.Ker j (r.row t b) := by
  obtain ⟨⟨_, _, ⟨_, _⟩, _, _⟩, ⟨_, _⟩, _⟩ := And.intro h (S.side j).mem
  have := c.mem.1
  refine ((S.side j).le _).trans ?_
  generalize (S.side j).t = x at *
  exact S.ker_mono j (ample_of (T := x) g.ample (by linarith) (r.pos (t - c.T) (b - c.T) (1 - c.T) (by rw [r.eq]; module)).1 Y') (r.pos (c.T - x) (c.T - x) (c.T - x) (by rw [r.eq]; module))

theorem killed_le (k : r.Kills c.T 𝒵 z) : S.Γ (r.row t b - z) ≤ S.Ker j (r.row t b) := by
  have w := h.win r
  have am := ample_of g.ample c.quarter w.low Y'
  obtain ⟨_, _, ⟨_, _⟩, _, _⟩ := h
  have := c.mem.1; have := d.cast_nonneg (α := ℝ)
  have low : IsAmple (Y'.all.rich H) (r.row t b - z) := ample_of r.ample one_pos (k.small.2.add (r.pos t (b - c.T) 0 rfl).1).congr Y'
  refine (S.side j).shows.kills low am (S.deep j).plain (by simpa using k.nonneg) ((S.deep j).kills _ k.mem k.nonneg _ _ ?_
    (((In.of (cvx am) w.high).add g.near).mono g.cp (by nlinarith)) (by push_cast; module))
  exact ((In.of (K := c.K + 3) (cvx low) ((((w.high.add k.small.1).add g.le).add (r.pos 1 (1 - c.T) 1 rfl).1).congr (by rw [r.eq]; module))).add g.near).mono g.cp (by nlinarith)

theorem image_near (k : Good c t b') (l : b' ∈ Set.Icc b (b + c.step d)) : Rk (S.Ker j (r.row t b')) ((S.side j).Z (r.row t b - c.T • g.u)) ≤ 2 * .ofReal c.η := by
  have near := (S.side j).near (a := r.row t b' - (S.side j).t • g.u)
  obtain ⟨⟨_, _, ⟨_, _⟩, _, _⟩, ⟨_, _⟩, _⟩ := And.intro h (S.side j).mem
  obtain ⟨⟨_, _, small⟩, ⟨_, _⟩, _, _⟩ := And.intro (c.step_spec d) (And.intro k.base l)
  generalize (S.side j).t = x at *
  rw [sub_add_cancel] at near
  rw [two_mul]
  refine (Rk.triangle ..).trans (add_le_add (near ⟨(r.pos (t - x - c.T) (b' - x - c.T) (1 - x - c.T) (by rw [r.eq]; module)).1,
    (r.pos (c.K - t + x) (c.K - b' + x) (c.K - 1 + x) (by rw [r.eq]; module)).1⟩) (le_trans ?_ (ENNReal.ofReal_le_ofReal small)))
  exact ((S.side j).image.slow ⟨c.m'0, le_add_of_nonneg_left c.m0.le⟩ (r.pos (t - c.T) (b - c.T) (1 - c.T) (by rw [r.eq]; module)).1
    (r.pos (c.K - t + c.T) (c.K - b + c.T) (c.K - 1 + c.T) (by rw [r.eq]; module)).1 (r.pos (c.T - x) (b' - b + c.T - x) (c.T - x) (by rw [r.eq]; module))
    (r.pos (2 * c.step d - c.T + x) (2 * c.step d - c.T + x - b' + b) (2 * c.step d - c.T + x) (by rw [r.eq]; module)).1 ⟨by linarith, by linarith⟩).2

theorem linked (k : Good c t b') (l : b' ∈ Set.Icc b (b + c.step d)) (rift : Exact.projectionDefect (V := fun j => (M j).obj (r.row t b + g.h)) Rk j (R _) ≤ .ofReal ε)
    {Z : Bool → Submodule Y'.Cᵐᵒᵖ S.V} (mem : ∀ j, Z j ∈ Set.Icc ((S.side j).Z (r.row t b' - c.T • g.u)) (S.Ker j (r.row t b'))) :
    Rk (S.Γ (r.row t b')) (S.Rel (r.row t b) ⊔ Z j) ≤ .ofReal ε + 7 * .ofReal c.η ∧ Rk (S.Rel (r.row t b) ⊓ Z j) (Z (!j)) ≤ .ofReal ε + 7 * .ofReal c.η := by
  obtain ⟨onto, single⟩ := S.graph j (h.win r) rift
  obtain ⟨_, _, small⟩ := c.step_spec d
  have near (j) := (Rk.anti_right (mem j).1).trans (S.image_near r j k k ⟨le_rfl, by linarith⟩)
  have back := (Rk.mono (mem j).2 (S.image_le r j h)).trans (S.image_near r j h k l)
  have am := ample_of g.ample c.quarter (h.win r).low Y'
  obtain ⟨⟨_, _, ⟨_, _⟩, _, _⟩, _, _⟩ := And.intro h l
  have up := r.pos (a := r.row t b' - r.row t b) 0 (b' - b) 0 (by module)
  have grows := (S.free.slow (k := c.K) ⟨c.m0, le_add_of_nonneg_right c.m'0.le⟩ (cvx am) (r.pos (c.K - t) (c.K - b) (c.K - 1) (by rw [r.eq]; module)).1 up (θ := 2 * c.step d)
    (r.pos (2 * c.step d) (2 * c.step d - b' + b) (2 * c.step d) (by rw [r.eq]; module)).1 ⟨by linarith, by linarith⟩).2.trans (ENNReal.ofReal_le_ofReal small)
  replace near (j) := (Rk.mono_left (S.ker_mono j am up)).trans (near j)
  constructor
  · grw [Rk.triangle _ (S.Γ (r.row t b)), grows, Rk.triangle _ (S.Rel (r.row t b) ⊔ S.Ker j (r.row t b)), onto, Rk.sup_sup, Rk.self, near]
    exact le_iff_exists_add.2 ⟨2 * .ofReal c.η, by ring⟩
  grw [Rk.triangle _ (S.Rel (r.row t b) ⊓ S.Ker j (r.row t b)), Rk.inf_inf, Rk.self, back, Rk.triangle _ (S.Ker (!j) (r.row t b)), single, near]
  exact le_of_eq (by ring)

omit h in
theorem defect {f e κ} (x : Cvx (a - c.T • g.u)) (y : Cvx e) (inside : S.Rel a' ≤ S.Γ e) (m : θ ∈ Set.Ioc 0 c.T) (z : 0 ≤ ε) (h : Follows g R θ ε a a' f) {s} (small : ‖s‖ ≤ θ) (k : X.vol a ≤ κ * X.vol g.u)
    (k' : X.vol e.1 ≤ κ * X.vol g.u) : Rk (S.Γ e ⊓ ((S.Rel a).map (S.ρ (Transport.ground Y' f)) ⊔ (S.ρ s).range)) (S.Rel a') ≤ .ofReal (c.m * κ * (3 + d / c.T) * θ + ε) := by
  obtain ⟨t, l, le⟩ := S.links.moves x m z h
  obtain ⟨v, ⟨s, rfl⟩, ⟨t, rfl⟩, rank⟩ := FormsAsCovers.Sheaf.Growth.exists_both s t
  have sub (s) : (S.ρ (v * s)).range ≤ (S.ρ v).range := map_mul S.ρ .. ▸ LinearMap.range_comp_le_range ..
  have := vol_pos g.big g.ample; have := c.m0; have := c.K0; have := c.mem.1; have := m.1
  have : 0 ≤ κ := nonneg_of_mul_nonneg_left ((Free.vol_nonneg X y).trans k') ‹_›
  have size {x} (k : x ≤ κ * X.vol g.u) : c.m / X.vol g.u * x ≤ c.m * κ := by grw [k]; exact le_of_eq (by field_simp)
  have share := Bridge.share_le Y'.C Rk S.ρ (A := S.Γ e) ((UltraPower.mk_surjective late).forall.2 fun c => fn_const Y' c ▸ S.free.maps y y (const_mem_sub c e)) v
  grw [rank, small, l, (S.free.len y).1, size k', ← ENNReal.ofReal_mul (by positivity)] at share
  grw [size k] at le
  refine (Rk.triangle _ (S.Γ e ⊓ (S.Rel a' ⊔ (S.ρ v).range)) _).trans ((add_le_add (le_trans ?_ le) (le_trans ?_ share)).trans ?_)
  · grw [Rk.inf_inf, Rk.self, zero_add, Rk.sup_le_add, Rk.eq_zero ((sub s).trans le_sup_right), add_zero]; exact Rk.anti_right (sup_le_sup_left (sub t) _)
  · rw [inf_comm, sup_inf_assoc_of_le _ inside, Rk.self_sup, inf_comm]; exact Rk.anti_right bot_le
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; exact le_of_eq (congrArg _ (by ring))

end Level

end FormsAsCovers.Summit.Robustness.Covers
