import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.FromTupleRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Moduli.RankBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.AlmostIsomorphicModules

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations QuaternionForms Filter Topology Set
open GaussianFoundations.Laurent hiding reach
open Transport (fixed ground)
open RamanujanBound (GrMod)
open Products.Rough (ex dm)
open Covers (Cvx)
open Robustness.Exact (off)
open Robustness.Link (kos gauge_le)

variable {P K : Type} [Grand.Limit.Divisors P] [OpField K] {d n : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b c h u v : Deg H} {η θ C : ℝ}

section

variable {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

variable (M c) in
def IsGeneratedInDegree : Prop := ∀ a, (Products.GradedSubmodules.gen (M := M) (a := c) ⊤).1 a = ⊤

theorem IsGeneratedInDegree.induction (k : IsGeneratedInDegree (M := M) c) {U : Submodule Kᵐᵒᵖ (M.obj a)} (l : ∀ s ∈ Y.all.sec ↑(a - c), ∀ v, hit M c a s v ∈ U) : U = ⊤ :=
  top_unique ((k a).ge.trans (iSup₂_le fun x deg => by obtain ⟨s, m, rfl⟩ := Tests.Filtration.exists_of deg; rintro _ ⟨v, -, rfl⟩; exact l s m v))

variable (M c) in
theorem exists_isGeneratedInDegree : ∃ (M' : _) (f : M' ⟶ M), IsGeneratedInDegree (M := M') c ∧ ∀ a, Function.Injective (f.app a).hom ∧ (f.app a).hom.range = (Products.GradedSubmodules.gen (M := M) (a := c) ⊤).1 a := by
  obtain ⟨M', f, k⟩ := Summit.Prime.StrongRankDescent.exists_sub (M := M) (Products.GradedSubmodules.gen (M := M) (a := c) ⊤).1 fun _ _ _ _ _ m => (Products.GradedSubmodules.gen (M := M) (a := c) ⊤).2 _ _ _ m
  refine ⟨M', f, fun a => Submodule.map_injective_of_injective (k a).1 (le_antisymm (Submodule.map_mono le_top) ?_), k⟩
  rw [Submodule.map_top, (k a).2]
  refine iSup₂_le fun x deg => ?_
  rintro _ ⟨v, -, rfl⟩
  obtain ⟨w, rfl⟩ := (k c).2.ge (mem_of_eq_of_mem (x := v) (by rw [GrMod.act_one]; rfl) (mem_gen (M := M) (s := 1) (by simpa using SetLike.one_mem_graded _) v))
  exact ⟨_, mem_gen deg w, congr($(f.comm _ _ _) w)⟩

theorem IsGeneratedInDegree.axes (k : IsGeneratedInDegree (M := M) c) {y : Fin (d + 1) → Subring.center Y.Ring} (div : Products.Lat.Divides Y y u (d • u.1)) (low : Cvx (a - c - d • u)) (e : a + u = b) :
    ⨆ i, (hit M a b (y i)).range = ⊤ := k.induction fun s m v => by
  subst e
  have mem i := Summit.Model.Over.mem_step (Y := Y) (u := u) (div.1 i) a
  obtain ⟨t, l, rfl⟩ := div.2 low s (Y.sec_le (le_of_eq (by push_cast; module)) m)
  replace l i : t i ∈ Y.all.sec ↑(a - c) := Y.sec_le (le_of_eq (by push_cast; module)) (l i)
  rw [sectionAction_sum fun i => Y.all.mul_mem_sub (l i) (mem i)]
  exact Submodule.sum_mem_iSup fun i => ⟨_, sectionAction_sectionAction (l i) (mem i) v⟩

theorem IsGeneratedInDegree.isGeneratedInDegree_add (k : IsGeneratedInDegree (M := M) c) (am : Transport.IsAmple (Y.all.rich H) (a - c)) (cv : Cvx (b - a)) : (Products.GradedSubmodules.gen (M := M) (a := a) ⊤).1 b = ⊤ := by
  obtain ⟨n, n0, dom⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop (0 : ℝ)).and (am.eventually (d • (b - a))))).exists
  have low : Cvx (a - c - d • (n : ℝ)⁻¹ • (b - a)) := ((Cvx.of (a := (n : ℝ) • (a - c) - d • (b - a)) dom.2).smul (inv_pos.2 n0).le).congr (by match_scalars <;> field_simp)
  have step := cv.smul (inv_pos.2 n0).le
  have e : a + n • (n : ℝ)⁻¹ • (b - a) = b := by rw [← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0.ne', add_sub_cancel]
  generalize (n : ℝ)⁻¹ • (b - a) = u at low step e
  obtain ⟨y, chart, mem, -⟩ := Y.all.params step
  clear n0 dom cv
  induction n generalizing b with
  | zero =>
    obtain rfl : a = b := by simpa using e
    exact top_unique fun v _ => mem_of_eq_of_mem (x := v) (by rw [GrMod.act_one]; rfl) (mem_gen (M := M) (s := 1) (by simpa using SetLike.one_mem_graded _) v)
  | succ n ih =>
    refine top_unique ((k.axes (a := a + n • u) (Products.Spans.divides_of_isChart _ chart) (low.add (step.smul n.cast_nonneg)).congr (by rw [← e]; module)).ge.trans (iSup_le fun i => ?_))
    rintro _ ⟨v, rfl⟩; exact (Products.GradedSubmodules.gen (M := M) (a := a) ⊤).2 _ _ _ ((ih rfl).ge trivial)

theorem IsGeneratedInDegree.step (k : IsGeneratedInDegree (M := M) c) (z : Subring.center Y.Ring) (m : z.1 ∈ Y.all.sec v) (cv : Cvx v) (cu : Cvx u) (low : Cvx (a - c - d • u)) (e : a + u = b) :
    Rk ⊤ (hit M b (b + v) z).range ≤ (d + 1) * Rk ⊤ (hit M a (a + v) z).range := by
  obtain ⟨rfl, y, chart, mem, -⟩ := And.intro e (Y.all.params cu)
  refine (Rk.mono_left (k.axes (a := a + v) (b := a + u + v) (Products.Spans.divides_of_isChart _ chart) (low.add cv).congr (by abel)).ge).trans ?_
  refine (Rk.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ (Rk ⊤ (hit M a (a + v) z).range) fun i _ => ?_).trans_eq (by simp))
  rw [← Submodule.map_top, Rk.map_left]
  refine Rk.anti_right ?_
  rintro _ ⟨w, rfl⟩; exact ⟨_, sectionAction_comm z (Summit.Model.Over.mem_step m _) (Summit.Model.Over.mem_step (Y := Y) (u := u) (mem i) a) (by abel) w⟩

theorem IsGeneratedInDegree.coker (k : IsGeneratedInDegree (M := M) c) (fin : IsSlim M) (cc : Cvx c) (z : Subring.center Y.Ring) (m : z.1 ∈ Y.all.sec v) (cv : Cvx v) (pos : 0 < n) {ω}
    (low : Cvx (a - c - ((d + 1) * n) • v)) (ker : ∀ j < n, dm (hit M (a - j • v) (a - j • v + v) z).ker ≤ ω) :
    Rk ⊤ (hit M a (a + v) z).range ≤ (d + 1) * .ofReal (dm (⊤ : Submodule Kᵐᵒᵖ (M.obj (a + v))) / n + ω) := by
  let L (b) := dm (⊤ : Submodule Kᵐᵒᵖ (M.obj b))
  obtain ⟨j, i, le⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 pos.ne') (f := fun j => L (a - j • v + v) - L (a - (j + 1) • v + v)) (g := fun _ => L (a + v) / n) (by
    rw [Finset.sum_range_sub' (fun j => L (a - j • v + v)), Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity), zero_smul, sub_zero]
    exact sub_le_self _ (Products.Rough.ex_nonneg ..))
  rw [Finset.mem_range] at i
  have cu : Cvx (j • v) := (cv.smul j.cast_nonneg).congr
  replace low : Cvx (a - j • v - c - d • j • v) := (low.add ((cv.smul (sub_nonneg.2 (Nat.cast_le.2 i.le))).smul (d + 1).cast_nonneg)).congr
  have cb : Cvx (a - j • v) := ((low.add cc).add (cu.smul d.cast_nonneg)).congr
  obtain ⟨_, _⟩ := And.intro (fin cb) (fin (cb.add cv))
  have first : Rk ⊤ (hit M (a - j • v) (a - j • v + v) z).range ≤ .ofReal (L (a + v) / n + ω) := (Rk.ofReal_real ..).ge.trans <| ENNReal.ofReal_le_ofReal <| by
    have rank := Products.Rough.dim_map_eq_sub_dim_inf_ker (hit M (a - j • v) (a - j • v + v) z) ⊤
    rw [Submodule.map_top, top_inf_eq] at rank; rw [show a - (j + 1) • v + v = a - j • v by module] at le
    exact (Products.Rough.ex_of_le le_top).trans_le (by linarith only [rank, ker j i, le])
  exact (k.step z m cv cu low (sub_add_cancel ..)).trans (mul_le_mul_right first _)

theorem rk_falls (f : M' ⟶ M) {s} : Rk ((f.app b).hom.range.comap (hit M a b s)) (f.app a).hom.range ≤ Rk ⊤ (hit M' a b s).range + Rk (hit M a b s).ker ⊥ := by
  refine (Rk.triangle _ (((f.app a).hom.range.map (hit M a b s)).comap (hit M a b s)) _).trans (add_le_add ((Rk.comap_le ..).trans ?_) ?_)
  · rw [← Submodule.map_top (f.app b).hom, Rk.map_left]; exact Rk.anti_right (by rintro _ ⟨v, rfl⟩; exact ⟨_, ⟨v, rfl⟩, (map_sectionAction f v).symm⟩)
  grw [Submodule.comap_map_eq, Rk.sup_le_add, Rk.self, zero_add]; exact Rk.anti_right bot_le

theorem off_inside (f : M' ⟶ M) (inj : ∀ a, Function.Injective (f.app a).hom) {s} : off Rk (hit M' a b s) ≤ off Rk (hit M a b s) + Rk ⊤ (f.app a).hom.range := by
  refine (add_le_add (gauge_le Rk (f.app a).hom fun v (m : _ = _) => ⟨(map_sectionAction f v).symm.trans ((congrArg _ m).trans (map_zero _)), fun z => inj a (z.trans (map_zero _).symm)⟩ :
    _ ≤ Rk (hit M a b s).ker ⊥) ((gauge_le Rk (f.app b).hom fun v _ => ⟨trivial, ?_⟩ : _ ≤ Rk ⊤ ((f.app a).hom.range.map (hit M a b s))).trans ((Rk.triangle _ (hit M a b s).range _).trans
      (add_le_add le_rfl ((Rk.mono_left (Submodule.map_top _).ge).trans (Rk.map_le ..)))))).trans_eq (add_assoc ..).symm
  rintro ⟨_, ⟨w, rfl⟩, e⟩; exact ⟨w, inj b ((map_sectionAction f w).trans e)⟩

theorem exact_inside (f : M' ⟶ M) {s} {U V : Submodule _ _} : Rk ((U.comap (f.app a).hom).map (hit M' a b s)) (V.comap (f.app b).hom) ≤ Rk (U.map (hit M a b s)) V :=
  gauge_le Rk (f.app b).hom (by rintro _ ⟨v, m, rfl⟩; exact ⟨⟨_, m, (map_sectionAction f v).symm⟩, id⟩)

end

variable {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {M M' : GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {W W' : Bool → GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)}

structure IsInside (O : Order X H) (low : Deg H → Deg H) (k₀ o₀ h : Deg H) (f : M' ⟶ M) (g : ∀ j, M ⟶ W j) (U : Deg H → ∀ a, Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)) (n : ℕ) (η θ : ℝ) : Prop where
  full : ∀ a ∈ O.rows, ∀ o ∈ insert h (insert ((d + 1 : ℝ)⁻¹ • h) ((· • k₀) '' Iic (n + (d + 1)))), ∀ b, low a + o = b →
    Cvx b ∧ Rk ⊤ ((f.app b).hom.range ⊔ ((g true).app b).hom.ker ⊓ ((g false).app b).hom.ker) ≤ .ofReal η
  both : ∀ a ∈ O.rows, letI b := low a + (d + 1 : ℝ)⁻¹ • h; Rk (((g true).app b).hom.ker ⊓ ((g false).app b).hom.ker) (U a b) ≤ .ofReal η
  gen : ∀ a ∈ O.rows, (Products.GradedSubmodules.gen (M := M') (a := k₀ + o₀) ⊤).1 (low a) = ⊤
  back : ∀ a ∈ O.rows, ∀ c, Injects M O.p θ (η / 2) c → Cvx (low a - c) → Cvx (θ • O.p - (a - c)) → Cvx c ∧ ∃ s, Rk ((f.app (low a)).hom.range.comap (hit M c _ s)) (f.app c).hom.range ≤ .ofReal η
  narrow : ∀ a ∈ O.rows, ∀ δ > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ e : Deg H, Cvx e ∧ Cvx (θ • O.p - e) → ∀ s ∈ X.self.all.sec e, 1 - θ ≤ ‖X.self.fn s‖ →
    Rk ((f.app (low a + e)).hom.range.comap (hit M (low a) _ s)) (f.app _).hom.range ≤ .ofReal δ

set_option maxHeartbeats 1600000 in
theorem Stock.inside {O low k₀ o₀ U θ₂} {g : ∀ j, M ⟶ W j} {f : M' ⟶ M} (S : Stock O low k₀ o₀ g U h n C η θ θ₂) (I : IsInside O low k₀ o₀ h f g U n η θ) (fin : IsSlim M)
    (inj : ∀ a, Function.Injective (f.app a).hom) {g' : ∀ j, M' ⟶ W' j} (e : ∀ j, W' j ⟶ W j) (square : ∀ j, g' j ≫ e j = f ≫ g j)
    (image : ∀ j a, Function.Surjective ((g' j).app a).hom ∧ Function.Injective ((e j).app a).hom) (pos : 0 ≤ η ∧ 0 ≤ C ∧ Cvx O.p) :
    Stock O low k₀ o₀ g' (fun a b => (U a b).comap (f.app b).hom) h n C ((2 ^ (d + 1) + 4) * η) θ θ₂ := by
  obtain ⟨η0, C0, cp⟩ := pos
  have most {x : ENNReal} (i : ℕ) (l : x ≤ i * .ofReal η) (k : i ≤ 2 ^ (d + 1) + 4) : x ≤ .ofReal ((2 ^ (d + 1) + 4) * η) := by rw [ENNReal.ofReal_mul' η0]; grw [l, k]; norm_cast
  have one {x : ENNReal} (l : x ≤ .ofReal η) := most (x := x) 1 (by simpa) (by simp)
  have four : 4 * η ≤ (2 ^ (d + 1) + 4) * η := by gcongr; simp
  have val j {a} v : ((e j).app a).hom (((g' j).app a).hom v) = ((g j).app a).hom ((f.app a).hom v) := congr(($(square j).app a).hom v)
  have zero j {a v} (z : ((e j).app a).hom v = 0) : v = 0 := (image j a).2 (z.trans (map_zero _).symm)
  have ker j a : ((g' j).app a).hom.ker = ((g j).app a).hom.ker.comap (f.app a).hom :=
    Submodule.ext fun v => ⟨fun z => (val j v).symm.trans ((congrArg _ z).trans (map_zero _)), fun z => zero j ((val j v).trans z)⟩
  have side j {a} : ((g true).app a).hom.ker ⊓ ((g false).app a).hom.ker ≤ ((g j).app a).hom.ker := by cases j; exacts [inf_le_right, inf_le_left]
  have here {a} (m : a ∈ O.rows) := I.full a m _ (.inr (.inr ⟨0, by simp, rfl⟩)) (low a) (by simp)
  have fills j {b} (l : Rk ⊤ ((f.app b).hom.range ⊔ ((g true).app b).hom.ker ⊓ ((g false).app b).hom.ker) ≤ .ofReal η) : Rk ⊤ ((e j).app b).hom.range ≤ .ofReal η := by
    rw [← LinearMap.range_eq_top.2 (S.onto j b), ← Submodule.map_top, Rk.map_left]
    exact (Rk.anti_right (sup_le (by rintro _ ⟨v, rfl⟩; exact ⟨_, val j v⟩) ((side j).trans (LinearMap.ker_le_comap _)))).trans l
  have common j {ι : Type} {a b} (s : ι → _) : Rk (⨅ i, (hit (W' j) a b (s i)).ker) ⊥ ≤ Rk (⨅ i, (hit (W j) a b (s i)).ker) ⊥ := gauge_le Rk ((e j).app a).hom fun v m =>
    ⟨(Submodule.mem_iInf _).2 fun i => (map_sectionAction (e j) v).symm.trans ((congrArg _ ((Submodule.mem_iInf _).1 m i)).trans (map_zero _)), zero j⟩
  have light j {b} (cb : Cvx b) (l : dm (socle (W j) b h) ≤ η ∧ 2 * C * dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj b)) ≤ 1) :
      dm (socle (W' j) b h) ≤ (2 ^ (d + 1) + 4) * η ∧ 2 * C * dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W' j).obj b)) ≤ 1 :=
    have := fin.onto (g j) (S.onto j) cb
    ⟨(ENNReal.toReal_mono (Rk.ne_top _ _) (common j _)).trans (l.1.trans (by linarith only [four, η0])), le_trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (Rk.ne_top ⊤ ⊥) (gauge_le Rk ((e j).app b).hom fun _ _ => ⟨trivial, zero j⟩)) (by positivity)) l.2⟩
  have ties {b V} (t : IsNearIsoToQuotients ⊤ V (fun j => ((g j).app b).hom.ker) (.ofReal η)) (l : Rk ⊤ ((f.app b).hom.range ⊔ ((g true).app b).hom.ker ⊓ ((g false).app b).hom.ker) ≤ .ofReal η)
      (k : Rk (((g true).app b).hom.ker ⊓ ((g false).app b).hom.ker) V ≤ .ofReal η) :
      IsNearIsoToQuotients ⊤ (V.comap (f.app b).hom) (fun j => ((g' j).app b).hom.ker) (.ofReal ((2 ^ (d + 1) + 4) * η)) := fun j => by
    have := t.full ((Rk.triangle ..).trans (add_le_add l ((Rk.sup_sup ..).trans (add_le_add (Rk.self _).le ((Rk.self_inf ..).trans_le k))))) inf_le_right j (inf_le_left.trans (side j))
    simp only [IsNearIsoToQuotients, Transport.Frame.gauge_eq, inf_top_eq, ker] at t ⊢
    refine ⟨most 3 (le_trans (gauge_le Rk (f.app b).hom fun v _ => ?_) (this.trans_eq (by ring))) (by simp), fun i => one ((Rk.comap_le (f.app b).hom (V ⊓ _) _).trans ((t j).2 i))⟩
    refine ⟨trivial, fun m => ?_⟩
    obtain ⟨_, ⟨i, w, rfl⟩, z, n, e⟩ := Submodule.mem_sup.1 m
    exact Submodule.mem_sup.2 ⟨w, i, v - w, by rwa [Submodule.mem_comap, map_sub, ← e, add_sub_cancel_left], add_sub_cancel ..⟩
  refine ⟨(image · · |>.1), fun j a m => (S.sides j a m).imp fun x => .imp_right fun k i l => ⟨?_, light j (I.full a m _ (.inr (.inr ⟨i, le_add_right l, rfl⟩)) _ rfl).1 (k i l).2⟩,
    fun a m => ⟨ties (S.ties a m).1 (here m).2 (S.ties a m).2.1, ?_, by rw [I.gen a m, top_sup_eq, Rk.self]; exact bot_le⟩, fun j a m z k => ?_, fun j s a m b l k =>
    (S.units j a m b l k).imp_right (.imp_right fun k => most 2 ((off_inside (e j) (image j · |>.2)).trans ((add_le_add k (fills j (here m).2)).trans_eq (by ring))) (by simp)), fun {s} a m b l k => ?_,
    fun a m => ⟨ties (S.next a m).1 (I.full a m _ (.inr (.inl rfl)) _ rfl).2 (I.both a m), light false (I.full a m _ (.inl rfl) _ rfl).1 (S.next a m).2.1,
      (S.next a m).2.2.imp fun y => .imp_right fun l => one ((common false y).trans l)⟩, S.base.1, fun a m x z l δ δ0 θ θ0 => ?_⟩
  · refine most (2 ^ (d + 1) + 1) ((Summit.Prime.StrongRankDescent.kos_hom (η := η) (e j) _ fun r le => ?_).1.trans ((add_le_add (k i l).1 le_rfl).trans_eq (by push_cast; ring))) (by simp)
    rw [off, LinearMap.ker_eq_bot.2 (image j _).2, Rk.self, zero_add]
    exact fills j (I.full a m _ (.inr (.inr ⟨i + r, add_le_add l le, rfl⟩)) _ (by module)).2
  · rw [ker, ker]; exact one ((Rk.comap_le (f.app _).hom (_ ⊓ _) _).trans (S.ties a m).2.1)
  · exact ModuleCat.hom_ext (LinearMap.ext fun v => zero j (congr($((e j).comm _ _ _) v).trans congr($(S.kills j a m z k) _)))
  · obtain ⟨c, σ, q, T, ratio, ⟨clean, early, long⟩, den, num⟩ := S.letters a m b l k
    have sends {V o a b s} : Sends V η T o a b s → Sends (fun b => (V b).comap (f.app b).hom) ((2 ^ (d + 1) + 4) * η) (T.comap (f.app c).hom) o a b s :=
      .imp fun _ => .imp_right fun k i => ⟨one ((exact_inside f).trans (k i).1), one ((exact_inside f).trans (k i).2)⟩
    refine ⟨c, σ, q, _, ratio, ⟨clean.mono f (inj c) (by gcongr; exact le_mul_of_one_le_left (by tauto) (le_add_of_le_of_nonneg (one_le_pow₀ one_le_two) (by positivity))), early, ?_⟩, sends den, sends num⟩
    obtain ⟨cc, s, few⟩ := I.back a m c clean early ratio.narrow
    obtain ⟨_, _⟩ := And.intro (fin cc) (fin (here m).1)
    have size {b} (cb : Cvx b) (V) : dm (Submodule.comap (f.app b).hom V) = dm V - ex V (f.app b).hom.range := by
      have := fin cb
      rw [show ex V _ = ex V ((f.app b).hom.range ⊓ V) from congrArg ENNReal.toReal (Rk.inf_self ..).symm, Products.Rough.ex_of_le inf_le_right, sub_sub_cancel, ← Submodule.map_comap_eq]
      exact congrArg ENNReal.toReal ((Rk.map_eq (inj b) ..).symm.trans (congrArg _ (Submodule.map_bot _)))
    have : Rk T (f.app c).hom.range ≤ Rk (U a (low a)) (f.app _).hom.range + .ofReal (3 * η) := by
      grw [Rk.mono_left (le_top (a := T)), Rk.triangle ⊤ ((f.app (low a)).hom.range.comap (hit M c _ s)), few, ← Submodule.comap_top (hit M c (low a) s), Rk.comap_le,
        Rk.triangle ⊤ ((f.app (low a)).hom.range ⊔ ((g true).app _).hom.ker ⊓ ((g false).app _).hom.ker), (here m).2, Rk.sup_le_add, Rk.self, Rk.triangle (_ ⊓ _) (U a (low a)), (S.ties a m).2.1]
      rw [ENNReal.ofReal_mul' η0, ENNReal.ofReal_ofNat]; exact le_of_eq (by ring)
    replace this : ex _ _ ≤ ex _ _ + _ := ENNReal.toReal_le_add this (Rk.ne_top _ _) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    rw [size cc, size (here m).1]; linarith only [this, long, four]
  obtain ⟨ζ, few, ζ0, less⟩ := ((I.narrow _ l _ (half_pos δ0)).and (Ioc_mem_nhdsGT θ0)).exists
  filter_upwards [S.base.2 a m x z l _ (half_pos δ0) ζ ζ0] with s old i j
  obtain ⟨v, τ, β, narrow, den, num, near, le⟩ := old i j
  refine ⟨v, τ, β, ⟨narrow.1, (narrow.2.add (cp.smul (sub_nonneg.2 less))).congr⟩, den, num, ⟨by linarith only [near.1, less], near.2.trans less⟩, ?_⟩
  replace few := few v narrow τ den near.1
  generalize U (a + x • O.Z) = V, low (a + x • O.Z) = b at le few ⊢
  rw [← add_halves δ, ENNReal.ofReal_add (half_pos δ0).le (half_pos δ0).le]
  refine (Rk.triangle _ (((V b).map (hit M b (b + v) τ)).comap (f.app _).hom) _).trans (add_le_add (le_trans (gauge_le Rk (f.app _).hom ?_) le) ((gauge_le Rk (f.app _).hom ?_ :
    _ ≤ Rk ((V b ⊓ (f.app _).hom.range.comap (hit M b (b + v) τ)).map (hit M b (b + v) τ)) ((V b ⊓ (f.app b).hom.range).map (hit M b (b + v) τ))).trans
      ((Rk.map_le ..).trans ((Rk.inf_inf ..).trans (add_le_of_nonpos_of_le (Rk.self _).le few)))))
  · rintro _ ⟨w, m, rfl⟩; exact ⟨⟨_, m, (map_sectionAction f w).symm⟩, id⟩
  rintro w ⟨u, m, eq⟩
  refine ⟨⟨u, ⟨m, w, eq.symm⟩, eq⟩, ?_⟩
  rintro ⟨_, ⟨m, u, rfl⟩, eq⟩; exact ⟨u, m, inj _ ((map_sectionAction f u).trans eq)⟩

end FormsAsCovers.Summit.Robustness.Compare
