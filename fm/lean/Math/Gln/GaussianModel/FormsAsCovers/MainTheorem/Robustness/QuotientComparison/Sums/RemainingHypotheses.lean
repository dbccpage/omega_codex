import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.SummandTwists
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Modules.GeneratedSubmodule

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory RamanujanBound QuaternionForms
open Robustness.Covers (Cvx)
open Robustness.Compare (hit HasSmallDefect socle)
open Robustness.Link (kos gauge_le)
open Robustness.Exact (off)
open Products.Rough (hom_act dm)

variable {P K κ : Type} [Grand.Limit.Divisors P] [GaussianFoundations.Laurent.OpField K] [Fintype κ] [DecidableEq κ] {d n k : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex}
  {𝓞 : AddSubmonoid (Deg H)} {a b c h u v : Deg H} {η m : ℝ} {M V W : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

structure IsWellBehaved (M : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (𝓞 : AddSubmonoid (Deg H)) (h : Deg H) (n : ℕ) (η m : ℝ) : Prop where
  hasSmallDefect₂ : HasSmallDefect M h n (.ofReal η)
  poles : ∀ u ∈ 𝓞, ∃ y, Pairs.IsInverted u M y
  size (a : Deg H) : Weak.ample H a → Cvx (n • h - a) → elen (M.obj a) ≤ .ofReal m

theorem IsWellBehaved.twist_of_convex (q : IsWellBehaved M 𝓞 h n η m) (cv : Cvx u) (room : Cvx (n • h - (k • h + u))) : IsWellBehaved (M.twist u) 𝓞 h k η m :=
  ⟨fun _ _ _ p l r s t => Robustness.Compare.koszul_twist_eq_add.trans_le (q.hasSmallDefect₂ ((Weak.ample H).add p cv) (room.add l).congr r ((room.add s).add cv).congr t),
    fun b m => (q.poles b m).imp fun y i => ⟨i.1, i.2.1, fun a c p e => by
      have := i.2.2 (Cvx.add p cv) (show a + u + b = c + u by rw [← e, add_right_comm]); rwa [hit, add_sub_add_right_eq_sub] at this⟩,
    fun a p l => q.size (a + u) ((Weak.ample H).add p cv) (room.add l).congr⟩

theorem off_null (f : M ⟶ V) (p : off Rk (f.app a).hom = 0) (q : off Rk (f.app b).hom = 0) (s) : off Rk (hit M a b s) = 0 ↔ off Rk (hit V a b s) = 0 := by
  have comm : ∀ v, (f.app b).hom (hit M a b s v) = hit V a b s ((f.app a).hom v) := hom_act f _
  generalize (f.app a).hom = x, (f.app b).hom = y, hit M a b s = g, hit V a b s = g' at *
  simp only [off, add_eq_zero] at p q ⊢; simp only [← le_zero_iff] at p q ⊢
  refine ⟨fun k => ⟨?_, ?_⟩, fun k => ⟨?_, ?_⟩⟩
  · refine (Rk.triangle _ (x.range ⊓ g'.ker) _).trans (add_nonpos ((Rk.inf_self ..).trans_le ((Rk.mono_left le_top).trans p.2)) ?_)
    rw [← Submodule.map_comap_eq, Rk.map_left]
    exact (Rk.mono (X' := y.ker.comap g) (fun v z => (comm v).trans z) bot_le).trans ((Rk.triangle ..).trans (add_nonpos ((Rk.comap_le g ..).trans q.1) k.1))
  · refine (Rk.triangle ..).trans (add_nonpos q.2 ?_)
    rw [← Submodule.map_top, Rk.map_left]; exact (Rk.anti_right (by rintro _ ⟨v, rfl⟩; exact ⟨_, (comm v).symm⟩)).trans k.2
  · exact (Rk.mono_left (X' := g'.ker.comap x) fun v (z : _ = _) => (comm v).symm.trans ((congrArg y z).trans (map_zero y))).trans
      ((Rk.triangle ..).trans (add_nonpos ((Rk.comap_le x ..).trans k.1) p.1))
  refine (Rk.triangle _ (g.range ⊔ y.ker) _).trans (add_nonpos ?_ ((Rk.sup_le_add ..).trans (add_nonpos (Rk.self _).le ((Rk.anti_right bot_le).trans q.1))))
  rw [← Submodule.comap_map_eq]
  refine (Rk.comap_le y ⊤ _).trans ((Rk.triangle ..).trans (add_nonpos k.2 ?_))
  rw [← Submodule.map_top, Rk.map_left]; exact (Rk.anti_right (by rintro _ ⟨v, rfl⟩; exact ⟨_, ⟨v, rfl⟩, comm v⟩)).trans p.2

theorem IsWellBehaved.twin {X Y : Generic.Part V} {X' Y' : Generic.Part W} (q : IsWellBehaved (Y.mod X) 𝓞 h n η m) (t : Twin u Y X Y' X') (cv : Cvx u) (room : Cvx (n • h - (k • h + u))) :
    IsWellBehaved (Y'.mod X') 𝓞 h k η m := by
  replace q := q.twist_of_convex cv room
  obtain ⟨Z, f, g, null⟩ := t.joins_ray (S := {a | Cvx a}) (η := 0) le_rfl fun _ c => ⟨c, (Rk.self _).trans_le zero_le⟩
  generalize (Y.mod X).twist u = A at *; generalize Y'.mod X' = B at *
  refine ⟨fun a v x p l r s t => ?_, fun b m => (q.poles b m).imp fun y i => ⟨i.1, i.2.1, fun a c p e => ?_⟩, fun a p l => le_trans ?_ (q.size a p l)⟩
  · have row (i : ℕ) := null _ (Cvx.add (Weak.isConvex_of_ample p) (Products.Rough.convex_nsmul (Weak.isConvex_of_ample r) i))
    grw [(kos_hom g _ fun i _ => (row i).2).2, (kos_hom f _ fun i _ => (row i).1).1, q.hasSmallDefect₂ p l r s t]; simp
  · have x := null a p; have z := null c (e ▸ Cvx.add p i.1)
    simp only [ENNReal.ofReal_zero, le_zero_iff] at x z
    exact (off_null g x.2 z.2 _).1 ((off_null f x.1 z.1 _).2 (i.2.2 p e))
  have := null a (Weak.isConvex_of_ample p)
  grw [Rays.elength_eq_rank_top_bot, Rays.elength_eq_rank_top_bot, (finite_of_off this.2).2, (finite_of_off this.1).1]; simp

theorem IsWellBehaved.length (q : IsWellBehaved M 𝓞 h n η m) (low : Weak.ample H a) (high : Cvx (n • h - a)) (pole : b ∈ 𝓞) : Rk (⊤ : Submodule Kᵐᵒᵖ (M.obj (a + b))) ⊥ ≤ .ofReal m :=
  (Rk.triangle ..).trans (add_le_of_nonpos_of_le (le_add_self.trans ((q.poles b pole).choose_spec.2.2 (Weak.isConvex_of_ample low) rfl).le)
    ((le_self_add.trans (Rk.range_add_ker _).le).trans ((Rays.elength_eq_rank_top_bot _).ge.trans (q.size a low high))))

theorem IsWellBehaved.socle (q : IsWellBehaved M 𝓞 h n η m) (low : Weak.ample H a) (high : Cvx (n • h - a)) (p : b ∈ 𝓞) (r : c ∈ 𝓞) : Rk (socle M (a + b) (n • h + c)) ⊥ ≤ .ofReal η := by
  have am : Weak.ample H (n • h) := add_sub_cancel a (n • h) ▸ (Weak.ample H).add low high
  have ca : Cvx a := Weak.isConvex_of_ample low; have ch : Cvx (n • h) := Weak.isConvex_of_ample am
  obtain ⟨⟨x, chart, mem, -⟩, ⟨y, i⟩, z, j⟩ := And.intro (𝕐.all.params ch) (And.intro (q.poles b p) (q.poles c r))
  refine (Rk.triangle ..).trans (add_le_of_nonpos_of_le ((Robustness.Compare.rk_iInf (U' := ⊥) (η := 0) (hit M (a + b) (a + b + n • h) <| x ·) fun l => ?_).trans_eq (mul_zero _))
    ((i.common ⟨ca, ch⟩ mem).trans ((Robustness.Compare.socle_le mem).2.trans (q.hasSmallDefect₂ low high am Cvx.zero.congr (Products.Spans.divides_of_isChart _ chart)))))
  refine (Rk.mono_left ?_).trans (le_self_add.trans (j.2.2 ((ca.add i.1).add ch) rfl).le)
  rw [Submodule.map_le_iff_le_comap, Robustness.Compare.socle, ← add_assoc]
  exact fun v k => (Robustness.Compare.sectionAction_sectionAction (Summit.Model.Over.mem_step (mem l) _) (Summit.Model.Over.mem_step j.2.1 _) v).trans
    ((Submodule.mem_iInf _).1 k ⟨_, 𝕐.sec_le (add_comm ..).le (𝕐.all.mul j.2.1 (mem l))⟩)

section

variable {Z : κ → GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {𝓟 : κ → AddSubmonoid (Deg H)} {r : κ → Deg H} {ε μ : κ → ℝ} (q : ∀ l, IsWellBehaved (Z l) (𝓟 l) (r l) n (ε l) (μ l)) (e : W ⟶ Strong.piMod Z)
include q

theorem fills_sum {N : ℕ} (first : Function.Surjective (e.app c).hom) (step : Weak.ample H u) (low : Weak.ample H (c - d • u)) (high : ∀ l, Cvx (n • r l - (c + N • u)) ∧ b ∈ 𝓟 l) :
    Rk ⊤ (e.app (c + N • u + b)).hom.range ≤ (d + 2) ^ N * ∑ l, .ofReal (ε l) := by
  let G l := Products.GradedSubmodules.gen (M := Z l) (a := c) ⊤
  have le a : Submodule.pi .univ (fun l => (G l).1 a) ≤ (e.app a).hom.range := (Submodule.iSup_map_single ..).ge.trans <| iSup_le fun l =>
    Submodule.map_le_iff_le_comap.2 <| iSup₂_le fun x m => by
      rintro _ ⟨v, -, rfl⟩
      obtain ⟨w, eq⟩ := first (Pi.single l v)
      exact ⟨_, (hom_act e x w).trans ((congrArg _ eq).trans (funext fun j => (Pairs.pi_act (M := Z) m _ j).trans
        (Pi.apply_single (fun j v => ((Z j).act c a x).hom v) (fun _ => map_zero _) l v j)))⟩
  refine (Rk.mono (Submodule.pi_top (R := Kᵐᵒᵖ) (φ := fun l => (Z l).obj (c + N • u + b)) .univ).ge (le _)).trans ?_
  rw [Rk.pi, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => rank_generated_le_pow_mul (q l).hasSmallDefect₂ (G l) (top_unique fun v _ => Set.mem_of_eq_of_mem (by rw [GrMod.act_one]; rfl)
    (Robustness.Compare.mem_gen (M := Z l) (b := c) ((sub_self c).symm ▸ SetLike.one_mem_graded _) v)) step low (high l).1 ((q l).poles b (high l).2).choose_spec

theorem clear_sum {t} (inj : Function.Injective (e.app (a + b)).hom) (low : Weak.ample H a) (high : ∀ l, Cvx (n • r l - a) ∧ b ∈ 𝓟 l) :
    Rk (⊤ : Submodule Kᵐᵒᵖ (W.obj (a + b))) ⊥ ≤ ∑ l, .ofReal (μ l) ∧
      (Cvx (t - (a + b)) → (∀ l, 0 ≤ ε l ∧ c ∈ 𝓟 l ∧ Cvx (n • r l + c - (d + 1) • (t - (a + b)))) → Rays.Clear W (a + b) t (∑ l, ε l)) := by
  have key {U} (S : ∀ l, Submodule Kᵐᵒᵖ ((Z l).obj (a + b))) (k : ∀ v ∈ U, ∀ l, (e.app (a + b)).hom v l ∈ S l) : Rk (U : Submodule Kᵐᵒᵖ (W.obj (a + b))) ⊥ ≤ ∑ l, Rk (S l) ⊥ := by
    rw [← Rk.pi, Submodule.pi_univ_bot]; exact gauge_le Rk (e.app (a + b)).hom fun v m => ⟨fun l _ => k v m l, fun z => inj (z.trans (map_zero _).symm)⟩
  refine ⟨(key (fun _ => ⊤) fun _ _ _ => trivial).trans (Finset.sum_le_sum fun l _ => (q l).length low (high l).1 (high l).2), fun cv near => ?_⟩
  obtain ⟨y, chart, -⟩ := 𝕐.all.params cv
  refine ⟨(𝕐.all.of (t - (a + b)) <| y ·), fun _ => Tests.Filtration.of_mem .., (key _ fun v k l => ?_).trans ((Finset.sum_le_sum fun l _ =>
    (q l).socle low (high l).1 (high l).2 (near l).2.1).trans (ENNReal.ofReal_sum_of_nonneg fun l _ => (near l).1).ge)⟩
  exact Robustness.Compare.le_socle (Products.Spans.divides_of_isChart _ chart) (near l).2.2 (add_sub_cancel ..) ((Submodule.mem_iInf _).2 fun i =>
    (Pairs.pi_act (M := Z) (Tests.Filtration.of_mem ..) _ l).symm.trans (congrFun ((hom_act e _ v).symm.trans ((congrArg _ ((Submodule.mem_iInf _).1 k i)).trans (map_zero _))) l))

end

theorem clear_twist (k : Rays.Clear W (a + c) (b + c) η) : Rays.Clear (W.twist c) a b η := k.imp fun _ => .imp_left fun m => by rwa [add_sub_add_right_eq_sub] at m

set_option maxHeartbeats 800000 in
theorem IsWellBehaved.tiny {N : ℕ} {B} (q : IsWellBehaved W 𝓞 h n η m) (g : M ⟶ W) (onto : ∀ a, Function.Surjective (g.app a).hom) (fin : Robustness.Compare.IsSlim M) (pole : b ∈ 𝓞)
    (pos : 0 < k ∧ 0 < N ∧ 0 ≤ η ∧ B ≤ k * η) (cv : Cvx v ∧ 0 ≤ v.1) (low : Weak.ample H (a - c - ((d + 1) * k) • v))
    (early : Weak.ample H (c - (d / N : ℝ) • (a + k • v - c))) (high : Cvx (n • h - (a + k • v)))
    (thick : ∀ x ∈ Set.Icc (-k : ℝ) k, letI t := a + b + x • v; dm (⊤ : Submodule Kᵐᵒᵖ (M.obj t)) ≤ B ∧ dm (hit M t (t + v) 1).ker ≤ η) :
    off Rk (hit W (a + b) (a + b + v) 1) ≤ .ofReal ((d + 2) * ((d + 2) ^ N + 2 * d + 3) * η) := by
  obtain ⟨k0, N0, η0, light⟩ := pos
  have gap : Cvx (a - c - ((d + 1) * k) • v) := Weak.isConvex_of_ample low
  have far := (Weak.ample H).add low (Products.Rough.convex_nsmul cv.1 ((d + 1) * k)); rw [sub_add_cancel] at far
  have ac : Cvx (a - c) := Weak.isConvex_of_ample far
  have cc : Cvx c := (Cvx.add (Weak.isConvex_of_ample early) ((ac.add (cv.1.smul k.cast_nonneg)).smul (x := d / N) (by positivity))).congr
  have am : Weak.ample H a := sub_add_cancel a c ▸ (Weak.ample H).add far cc
  have cb : Cvx b := (q.poles b pole).choose_spec.1; have top : Cvx (a + b) := Cvx.add (Weak.isConvex_of_ample am) cb
  have under a : Rk (⊤ : Submodule Kᵐᵒᵖ (W.obj a)) ⊥ ≤ Rk (⊤ : Submodule Kᵐᵒᵖ (M.obj a)) ⊥ := (Rk.mono_left (LinearMap.range_eq_top.2 (onto a)).ge).trans (le_self_add.trans (Rk.range_add_ker _).le)
  have slim : Robustness.Compare.IsSlim W := fun a c => ⟨ne_top_of_le_ne_top (fin c).1 (under a)⟩
  obtain ⟨I, f, springs, same⟩ := Robustness.Compare.exists_isGeneratedInDegree (M := M) (c := c)
  have less a : Rk (⊤ : Submodule Kᵐᵒᵖ (I.obj a)) ⊥ ≤ Rk (⊤ : Submodule Kᵐᵒᵖ (M.obj a)) ⊥ := gauge_le Rk (f.app a).hom fun _ _ => ⟨trivial, fun z => (same a).1 (z.trans (map_zero _).symm)⟩
  replace thick (i j : ℕ) (p : i ≤ k) (r : j ≤ k) {t} (e : a + b + (i - j : ℝ) • v = t) : dm (⊤ : Submodule Kᵐᵒᵖ (M.obj t)) / k ≤ η ∧ dm (hit M t (t + v) 1).ker ≤ η :=
    e ▸ (thick (i - j) (by rify at p r; constructor <;> linarith only [p, r, i.cast_nonneg (α := ℝ), j.cast_nonneg (α := ℝ)])).imp_left fun l => (div_le_iff₀' (by positivity)).2 (l.trans light)
  have coker (j : ℕ) (lt : j < k) : Rk ⊤ (hit W (a + b + j • v) (a + b + j • v + v) 1).range ≤ .ofReal (((d + 2) ^ N + 2 * (d + 1)) * η) := by
    have z : (N : ℝ) ≠ 0 := by positivity
    have rest := cv.1.smul (sub_nonneg.2 (Nat.cast_le.2 lt))
    have eq : c + N • (N : ℝ)⁻¹ • (a - c + (j + 1) • v) = a + (j + 1) • v := by match_scalars <;> field_simp; ring
    have fill := rank_generated_le_pow_mul (N := N) (e := c) q.hasSmallDefect₂ (Products.GradedSubmodules.map (f ≫ g) ⊤) (top_unique ((onto c).forall.2 fun v _ =>
      let ⟨w, e⟩ := (same c).2.ge (Set.mem_of_eq_of_mem (by rw [GrMod.act_one]; rfl) (Robustness.Compare.mem_gen (M := M) (b := c) ((sub_self c).symm ▸ SetLike.one_mem_graded _) v) : v ∈ _)
      ⟨w, trivial, congrArg (g.app c).hom e⟩)) (Rays.ample_times ((Weak.ample H).add far (Products.Rough.convex_nsmul cv.1 (j + 1))) (show 0 < (N : ℝ)⁻¹ by positivity))
      ((congrArg (Weak.ample H).Mem (by push_cast; module)).mp ((Weak.ample H).add early (rest.smul (x := d / N) (by positivity)))) (by rw [eq]; exact (high.add rest).congr (by push_cast; module))
      (q.poles b pole).choose_spec
    rw [eq, show a + (j + 1) • v + b = a + b + j • v + v by module] at fill
    have := springs.coker (a := a + b + j • v) (ω := η) (fun a c => ⟨ne_top_of_le_ne_top (fin c).1 (less a)⟩) cc 1 (𝕐.all.one cv.2) cv.1 k0 ((gap.add cb).add (cv.1.smul j.cast_nonneg)).congr fun i l => by
      have := @fin (a + b + j • v - i • v) ((((gap.add cb).add cc).add (cv.1.smul (j + d * k).cast_nonneg)).add (cv.1.smul (sub_nonneg.2 (Nat.cast_le.2 l.le)))).congr
      refine le_trans (ENNReal.toReal_mono (Rk.ne_top _ _) ?_) (thick j i lt.le l.le (t := a + b + j • v - i • v) (by module)).2
      exact gauge_le Rk (f.app _).hom fun w (z : _ = _) => ⟨(hom_act f _ w).symm.trans ((congrArg _ z).trans (map_zero _)), fun z => (same _).1 (z.trans (map_zero _).symm)⟩
    grw [show dm (⊤ : Submodule Kᵐᵒᵖ (I.obj (a + b + j • v + v))) ≤ dm (⊤ : Submodule Kᵐᵒᵖ (M.obj (a + b + j • v + v))) from
      ENNReal.toReal_mono (@fin (a + b + j • v + v) ((top.add (Products.Rough.convex_nsmul cv.1 j)).add cv.1)).1 (less _), (thick (j + 1) 0 lt k.zero_le (t := a + b + j • v + v) (by module)).1] at this
    refine (Rk.triangle ..).trans ((add_le_add fill ((Rk.map_left ..).trans_le ((Rk.anti_right ?_).trans this))).trans_eq ?_)
    · rintro _ ⟨w, rfl⟩; exact ⟨_, (hom_act (f ≫ g) _ w).symm⟩
    rw [ENNReal.ofReal_mul' η0, ENNReal.ofReal_add η0 η0]; norm_cast; push_cast; ring
  have ker := Robustness.Compare.ker_le_socle (a := a + b) (h := n • h + 0) slim top 1 (𝕐.all.one cv.2) cv.1 k0 (((high.add gap).add cc).add (cv.1.smul k.cast_nonneg)).congr
    fun j l => ENNReal.toReal_le_of_le_ofReal (by positivity) (coker j l)
  have first := coker 0 k0; rw [zero_smul, add_zero] at first
  have := slim top
  grw [show dm (Robustness.Compare.socle W (a + b) (n • h + 0)) ≤ η from ENNReal.toReal_le_of_le_ofReal η0 (q.socle am (high.add (cv.1.smul k.cast_nonneg)).congr pole (zero_mem _)),
    show dm (⊤ : Submodule Kᵐᵒᵖ (W.obj (a + b))) ≤ dm (⊤ : Submodule Kᵐᵒᵖ (M.obj (a + b))) from ENNReal.toReal_mono (fin top).1 (under _),
    (thick 0 0 k.zero_le k.zero_le (t := a + b) (by module)).1] at ker
  refine (add_le_add ((Rk.ofReal_real ..).ge.trans (ENNReal.ofReal_le_ofReal ker)) first).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end FormsAsCovers.Summit.Prime.StrongRankDescent
