import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Degrees.Units
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Base.Poles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.DeepBoxModulus

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Degrees
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Summit.Prime
open Grand.Limit (Divisors IsConvex)
open Products.Lat (unit unit_mem)
open Robustness.Link.Wide (Cone OnBase rationals)
variable {B : Ground} {P ι K : Type} [Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter}
  {𝓑 : ∀ n, Submodule ℚ (X.E n)} {a b u Z : Deg H} {n : Deg H → ℕ}
local notation "𝐡" => FormsAsCovers.Tests.Space.polar H

abbrev lower (C : Cone K Y.all n) (c : IsConvex a.1) : Cone K X.self.all fun g => n (g + a) :=
  ⟨fun g h s => C.act (g + a) (h + a) (Diagonal.PartialClassEmbedding.ground Y s),
    fun p q x y => by rw [map_add]; exact C.add (p.add c) (q.add c) (by simpa using Diagonal.PartialClassEmbedding.ground_mem Y x) (by simpa using Diagonal.PartialClassEmbedding.ground_mem Y y),
    fun p q r x y => by rw [map_mul]; exact C.mul (p.add c) (q.add c) (r.add c) (by simpa using Diagonal.PartialClassEmbedding.ground_mem Y x) (by simpa using Diagonal.PartialClassEmbedding.ground_mem Y y)⟩

theorem ground_fixed (f) : Diagonal.PartialClassEmbedding.ground Y (Summit.Transport.fixed X.self f) = Summit.Transport.fixed Y f := funext fun _ => UltraPower.map_mk ..

theorem isFlat_lower {C : Cone K Y.all n} (h : C.IsFlat 𝓑 (.id Y.Ring)) (c : IsConvex a.1) : (lower C c).IsFlat 𝓑 (.id X.self.Ring) := by
  have eq (g) : (lower C c).dim g = C.dim (g + a) := by simp [Cone.dim]
  refine ⟨fun {_ r _ Q g} v am small => ?_, fun {g _} p z => (h.thick (a := g + a) (p.add c) z).mono fun _ k => ?_⟩ <;> simp only [eq, Cone.Separates, map_one]
  · obtain ⟨x, y⟩ := h.step (a := g + a) v (am.imp fun _ => .imp_right fun k => (IsConvex.add k c).congr fun _ => by dsimp; ring) (by rw [add_sub_right_comm]; exact small.add c)
    have move {b b'} (e : b = b') {s w} (z : (C.act (g + a) b s).mulVec w = 0) : (C.act (g + a) b' s).mulVec w = 0 := e ▸ z
    exact ⟨(congrArg C.dim (add_right_comm ..)).trans x, fun w m z => y w m fun j => move (add_right_comm g Q a) (by simpa only [unit, RingHom.id_apply, ground_fixed] using z j)⟩
  rwa [add_right_comm]

theorem rank_act_le_rank_act_add {R : Inner Y H A} (k : R.IsLean 𝓑) (h c m) (on : OnBase 𝓑 Z) (cZ : IsConvex Z.1) (p : IsConvex a.1) (q : IsConvex b.1) {s} (mem : s ∈ Y.all.sec ↑(b - a)) :
    Mx.rk ((R.bare h c m).act a b s) ≤ Mx.rk ((R.bare h c m).act (a + Z) (b + Z) s) := by
  obtain ⟨y, i, full⟩ := k.exists_bijective h c on cZ
  have one := ((R.bare h c m).rk_mul p q mem (c := b + Z) (q.add cZ) (Cone.up i b)).2.2
  have two := ((R.bare h c m).rk_mul p (b := a + Z) (p.add cZ) (Cone.up i a) (c := b + Z) (t := s) (q.add cZ) (by rwa [add_sub_add_right_eq_sub])).2.1
  rw [Subring.mem_center_iff.1 y.2] at two
  linarith only [one, two, full m q]

theorem hasUnits [Finite ι] {R : ι → Inner Y H A} (h : B.SplitsAt tripleUltrafilter) (lean : ∀ i, (R i).IsLean 𝓑) {𝓐 : Subring X.F} (base : ∀ n, ∀ φ ∈ 𝓑 n, (X.chart n).x φ ∈ 𝓐)
    (on : OnBase 𝓑 Z) (cZ : IsConvex Z.1) (cu : IsConvex u.1) (large : ∃ δ > (0 : ℝ), δ • H.1 ≤ u.1) {first : Finset (Deg H)} (cv : ∀ a ∈ first, IsConvex a.1) {x : ℕ → ℝ}
    (x0 : 0 ≤ x) {ω η : ℝ} (lt : ω < η) (slim : ∀ᶠ m in atTop, ∀ i (box : B.Cell tripleUltrafilter), (∀ x, ‖box.ρ m x‖ = B.rank tripleUltrafilter m x) → ∀ a ∈ first,
      Mx.rk ((R i).act (a + u) (a + u) 1) ≤ Mx.rk ((R i).on box m a (a + u) 1) + ω) :
    HasUnits R 𝓐 (fun _ => .image2 (· + · • Z) first (.Ici (0 : ℝ))) (u + x · • Z) η := slim.mono fun m slim => by
  by_cases some : Nonempty ι ∧ ∃ c : B.Cell tripleUltrafilter, ∀ x, ‖c.ρ m x‖ = B.rank tripleUltrafilter m x; swap
  · exact ⟨0, ⟨zero_mem 𝓐, smul_zero, fun Y => Set.mem_of_eq_of_mem (funext fun _ => by simp [Summit.Transport.fixed]) (zero_mem (Y.all.sec _))⟩, fun i c e => (some ⟨⟨i⟩, c, e⟩).elim⟩
  obtain ⟨⟨⟨o⟩, c, same⟩, δ, δ0, large⟩ := And.intro some large
  have big := (lean o).big
  have ε0 := half_pos (sub_pos.2 lt)
  let fix : X.F →+* X.self.Ring := (Pi.constRingHom ..).comp ((UltraPower.diag late).comp X.self.change.hom).toRingHom
  have stock : Cone.Stocks X.self.all 𝓑 (.id X.self.Ring) ((𝓐 ⊓ FixedPoints.subring X.F 𝔖).map fix) := fun _ _ φ _ v =>
    ⟨fun j => unit X.self (φ j), fun _ j => Subring.mem_center_iff.1 (unit X.self (φ j)).2 _, fun j =>
      ⟨⟨_, ⟨base _ _ (v.mem j), fun _ => (X.chart _).smul_x ..⟩, rfl⟩, unit_mem _ fun p => (v.top p).2 ⟨j, rfl⟩, 1, X.self.all.one le_rfl, one_mul _⟩⟩
  have cW : IsConvex (x m • Z).1 := Divisors.smul_mem (x0 m) cZ
  have onW := on.smul (x0 m)
  dsimp only
  generalize x m • Z = W at cW onW ⊢
  obtain ⟨θ, ⟨_, ⟨y, my, rfl⟩, mem, near⟩, thick, θ0, small⟩ := ((Cone.eventually_section (a := 0) (fun l : ι × first => isFlat_lower ((lean l.1).isFlat h c m) (cv _ l.2.2)) stock
    ((rationals X.self).comp (Pi.constRingHom ..)) (fun _ => X.self.const_mem_sec _) big onW cW .zero ε0).and ((eventually_all.2 fun l : ι × first =>
      ((lean l.1).isFlat h c m).thick (a := l.2 + W) ((cv _ l.2.2).add cW) ε0).and (Ioc_mem_nhdsGT δ0))).exists
  have le : θ • H.1 ≤ u.1 := (smul_le_smul_of_nonneg_right small big.nonneg).trans large
  replace mem (Y : X.Over) : Summit.Transport.fixed Y y ∈ Y.all.sec ↑(θ • 𝐡 + W) :=
    ground_fixed (Y := Y) y ▸ Diagonal.PartialClassEmbedding.ground_mem Y (by rwa [zero_add, sub_zero, add_comm] at mem)
  have mem' (Y : X.Over) : Summit.Transport.fixed Y y ∈ Y.all.sec ↑(u + W) := Y.sec_le (add_le_add le le_rfl) (mem Y)
  refine ⟨y, ⟨my.1, my.2, mem'⟩, fun i box eq => Set.forall_mem_image2.2 fun a ma t (t0 : 0 ≤ t) b mb => ?_⟩
  have p := cv a ma
  have ct : IsConvex (t • Z).1 := Divisors.smul_mem t0 cZ
  have cθ : IsConvex (a + W + θ • 𝐡).1 := (p.add cW).add (Divisors.smul_mem θ0.le H.2)
  have ce : IsConvex (a + (u + W)).1 := p.add (cu.add cW)
  have step : 1 ∈ Y.all.sec ↑(a + (u + W) - (a + W + θ • 𝐡)) := Y.all.one ((sub_nonneg.2 le).trans_eq (congrArg Subtype.val (show u - θ • 𝐡 = _ by abel)))
  let C := (R i).bare h c m
  have dim {g : Deg H} (k : IsConvex g.1) : C.dim g = Mx.rk ((R i).act g g 1) := (lean i).size c m k
  have one := (C.rk_mul p cθ (s := Summit.Transport.fixed Y y) (by rw [add_assoc, add_comm W]; exact Cone.up (mem Y) a) ce step).2.2
  have two := (C.rk_mul (a := a + W) (p.add cW) cθ (Cone.up (g := θ • 𝐡) (Y.all.one (smul_nonneg θ0.le big.nonneg)) _) ce step).2.1
  have three := rank_act_le_rank_act_add (lean i) h c m onW cW p (b := a + u) (p.add cu) (Cone.up (Y.all.one ((smul_nonneg θ0.le big.nonneg).trans le)) a)
  have four := rank_act_le_rank_act_add (lean i) h c m (on.smul t0) ct p ce (Cone.up (mem' Y) a)
  replace near := (near (i, ⟨a, ma⟩)).2
  have rk {a a' b b' s s'} (x : a = a') (y : b = b') (z : s = s') : Mx.rk (C.act a b s) = Mx.rk (C.act a' b' s') := by subst x y z; rfl
  replace near := (rk (zero_add a) (zero_add a) (map_one (Diagonal.PartialClassEmbedding.ground Y))).ge.trans
    (near.trans_eq (congrArg (· + _) (rk (b := 0 + W + θ • 𝐡 + a) (b' := a + W + θ • 𝐡) (zero_add a) (by abel) (ground_fixed y))))
  rw [one_mul] at one two; rw [add_assoc] at three; rw [add_right_comm] at four
  have cast := h.rk_le c m (x := ((R i).act _ (a + t • Z + (u + W)) fun _ => Summit.Transport.fixed Y y).map A.ι)
    ((R i).isLocal ⟨p.add ct, (p.add ct).add (cu.add cW), fun _ => Cone.up (mem' Y) (a + t • Z)⟩) box fun x => (same x).trans (eq x).symm
  have top : Mx.rk ((R i).act (a + t • Z + (u + W)) (a + t • Z + (u + W)) 1) = Mx.rk ((R i).act (a + u) (a + u) 1) := by
    rw [add_add_add_comm, ← add_assoc, ← dim (g := a + u + t • Z + W) (((p.add cu).add ct).add cW), ← dim (g := a + u) (p.add cu)]
    exact ((lean i).dim_eq h c m onW cW ((p.add cu).add ct)).trans ((lean i).dim_eq h c m (on.smul t0) ct (p.add cu))
  have bound : Mx.rk ((R i).act b b 1) ≤ Mx.rk ((R i).act (a + u) (a + u) 1) := by
    obtain rfl | rfl := List.mem_pair.1 mb
    exacts [(Inner.rk_mono (lean i).regular (a := a + t • Z) (g := u + W) (p.add ct) (cu.add cW)).trans top.le, top.le]
  replace thick : C.dim (a + W + θ • 𝐡) ≤ Mx.rk (C.act a a 1) + (η - ω) / 2 := (thick (i, ⟨a, ma⟩)).1.trans_eq (congrArg (· + _) ((lean i).dim_eq h c m onW cW p))
  refine (bound.trans ((slim i c same a ma).trans (add_le_add (three.trans two) le_rfl))).trans (le_trans ?_ (add_le_add (four.trans cast) le_rfl))
  change _ ≤ Mx.rk (C.act _ _ _) + η
  linarith only [one, near, thick]

theorem hasUnits_of_uniform [Finite ι] {F ρ : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] [Fintype ρ] [DecidableEq ρ] {S : Yoneda.Exchange Y.C F} {T : Yoneda.NearSectionPair H S}
    {N : Yoneda.Sites T A} {M : ι → Y.Mod H} {o G v D : Deg H} {deg : ρ → Deg H} (σ : ∀ i, Yoneda.Scaled (M i) N o deg) {V ω η : ℝ}
    (uniform : ∀ i, ∃ τ > (0 : ℝ), ∀ (a : Deg H) (c : IsConvex a.1), IsConvex (G - a).1 → Mx.rk ((σ i).R a c).P ≤ V ∧
      (∀ (δ : Deg H) (x : IsConvex δ.1), IsConvex (v - δ).1 → |Mx.rk ((σ i).R a c).P - Mx.rk ((σ i).R (a + δ) (c.add x)).P| ≤ ω) ∧
      ∀ (m k : ℕ) (box : B.Cell tripleUltrafilter), (∀ x, ‖box.ρ m x‖ = B.rank tripleUltrafilter m x) → k + 1 ≤ τ * m → ∀ b s, b = a + v + k • D → Joins a b s → (∀ q, IsUnit (s q)) →
        Mx.rk ((σ i).R a c).P ≤ Mx.rk ((Yoneda.Sites.inner (σ i).R).on box m a b s) + 2 * ω)
    (lean : ∀ i, (Yoneda.Sites.inner (σ i).R).IsLean 𝓑) {𝓐 : Subring X.F} (base : ∀ n, ∀ φ ∈ 𝓑 n, (X.chart n).x φ ∈ 𝓐) (on : OnBase 𝓑 Z) (cZ : IsConvex Z.1)
    (cu : IsConvex u.1) (large : ∃ δ > (0 : ℝ), δ • H.1 ≤ u.1) (small : IsConvex (v - u).1 ∧ u.1 ≤ v.1) {first : Finset (Deg H)}
    (cv : ∀ a ∈ first, IsConvex a.1 ∧ IsConvex (G - a).1) {x : ℕ → ℝ} (x0 : 0 ≤ x) (lt : 3 * ω < η) :
    HasUnits (Yoneda.Sites.inner <| σ · |>.R) 𝓐 (fun _ => .image2 (· + · • Z) first (.Ici (0 : ℝ))) (u + x · • Z) η := by
  refine hasUnits N.splits lean base on cZ cu large (cv · · |>.1) x0 lt (eventually_all.2 fun i => ?_)
  obtain ⟨⟨τ, τ0, k⟩, δ, δ0, le⟩ := And.intro (uniform i) large
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop τ0).eventually_ge_atTop 1] with m deep box same a mem
  obtain ⟨p, low⟩ := cv a mem
  obtain ⟨-, size, rank⟩ := k a p low
  have pos := (smul_nonneg δ0.le (lean i).big.nonneg).trans le
  have j := Yoneda.Sites.joins_one Y (b := a + u) p (p.add cu) (le_add_of_nonneg_right pos)
  have j' := Yoneda.Sites.joins_one Y (b := a + v) j.2 (by rw [← add_sub_cancel u v]; exact p.add (cu.add small.1)) (add_le_add le_rfl small.2)
  replace rank := rank m 0 box same (by simpa) (a + v) 1 (by simp) (Yoneda.Sites.joins_one Y p j'.2 (le_add_of_nonneg_right (pos.trans small.2))) fun _ => isUnit_one
  have through := (((Yoneda.Sites.inner (σ i).R).bare N.splits box m).rk_mul p j.2 (j.3 0) j'.2 (j'.3 0)).1
  rw [Pi.one_apply, one_mul] at through
  rw [Yoneda.Sites.rk_one (σ i).R j.2]
  linarith! only [rank, through, (abs_le.1 (size u cu small.1)).1]

end FormsAsCovers.Summit.Robustness.Degrees
