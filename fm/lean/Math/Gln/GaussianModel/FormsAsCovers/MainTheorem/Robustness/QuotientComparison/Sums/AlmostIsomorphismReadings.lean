import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.SubquotientRayChange

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory RamanujanBound QuaternionForms Filter
open Robustness.Covers (Cvx)
open Robustness.Compare (hit HasSmallDefect)
open Robustness.Link (kos gauge_le)
open Robustness.Exact (off)
open Products.Rough (hom_act)

variable {P K ι : Type} [Grand.Limit.Divisors P] [GaussianFoundations.Laurent.OpField K] {d n : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {S : Set (Deg H)} {a b e h u : Deg H} {η δ : ℝ}
  {M V W : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

theorem Joins.flip : Joins M V S η → Joins V M S η := fun ⟨_, f, g, k⟩ => ⟨_, g, f, fun a m => (k a m).symm⟩

theorem joins_of_hom (f : M ⟶ V) (l : ∀ a ∈ S, off Rk (f.app a).hom ≤ .ofReal η) : Joins M V S η :=
  ⟨M, 𝟙 M, f, fun a m => ⟨(add_nonpos (Rk.eq_zero LinearMap.ker_id.le).le (Rk.eq_zero LinearMap.range_id.ge).le).trans zero_le, l a m⟩⟩

theorem off_after (f : M ⟶ V) (g : V ⟶ W) : off Rk ((f ≫ g).app a).hom ≤ off Rk (f.app a).hom + off Rk (g.app a).hom := by
  change off Rk ((g.app a).hom ∘ₗ (f.app a).hom) ≤ _
  generalize (g.app a).hom = g, (f.app a).hom = f
  exact (add_le_add ((Rk.triangle _ f.ker _).trans ((add_comm ..).trans_le (add_le_add le_rfl (Rk.comap_le f g.ker ⊥)))) ((Rk.triangle _ (.map g ⊤) _).trans
    ((add_comm ..).trans_le (add_le_add ((Rk.anti_right (LinearMap.range_comp f g).ge).trans (Rk.map_le g ..)) (Rk.anti_right (Submodule.map_top g).ge))))).trans_eq (add_add_add_comm ..)

theorem exists_fibre (f : M ⟶ W) (g : V ⟶ W) : ∃ (Z : _) (p : Z ⟶ M) (q : Z ⟶ V), ∀ a, off Rk (p.app a).hom ≤ off Rk (g.app a).hom ∧ off Rk (q.app a).hom ≤ off Rk (f.app a).hom := by
  let E a := LinearMap.eqLocus ((f.app a).hom ∘ₗ .fst Kᵐᵒᵖ (M.obj a) (V.obj a)) ((g.app a).hom ∘ₗ .snd ..)
  have keeps a b x : ∀ v ∈ E a, (M.act a b x).hom.prodMap (V.act a b x).hom v ∈ E b := fun v m => (hom_act f x v.1).trans ((congrArg _ m).trans (hom_act g x v.2).symm)
  let Z : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ) := .mk' (fun a => .of _ (E a)) (fun a b x _ => ModuleCat.ofHom (LinearMap.restrict _ (keeps a b x))) (fun _ _ _ _ _ _ => by ext <;> simp)
    (fun _ _ => by ext <;> simp) fun _ _ c _ y m _ _ => by ext <;> simp [← M.act_comp m c y, ← V.act_comp m c y]
  refine ⟨Z, GrMod.homMk (fun a => ModuleCat.ofHom (.fst .. ∘ₗ (E a).subtype)) fun _ _ _ m => by rw [GrMod.mk'_act m]; rfl,
    GrMod.homMk (fun a => ModuleCat.ofHom (.snd .. ∘ₗ (E a).subtype)) fun _ _ _ m => by rw [GrMod.mk'_act m]; rfl, fun a => ⟨add_le_add ?_ ?_, add_le_add ?_ ?_⟩⟩
  · exact gauge_le Rk (.snd .. ∘ₗ (E a).subtype) fun v (z : v.1.1 = 0) => ⟨Eq.trans v.2.symm ((congrArg (f.app a).hom z).trans (map_zero _)), fun k => Subtype.ext (Prod.ext z k)⟩
  · exact gauge_le Rk (f.app a).hom fun v _ => ⟨trivial, fun ⟨w, e⟩ => ⟨⟨(v, w), e.symm⟩, rfl⟩⟩
  · exact gauge_le Rk (.fst .. ∘ₗ (E a).subtype) fun v (z : v.1.2 = 0) => ⟨Eq.trans v.2 ((congrArg (g.app a).hom z).trans (map_zero _)), fun k => Subtype.ext (Prod.ext k z)⟩
  exact gauge_le Rk (g.app a).hom fun v _ => ⟨trivial, fun ⟨w, e⟩ => ⟨⟨(w, v), e⟩, rfl⟩⟩

theorem Joins.next (k : Joins M V S η) (l : Joins V W S δ) (η0 : 0 ≤ η) (δ0 : 0 ≤ δ) : Joins M W S (η + δ) := by
  obtain ⟨⟨_, f, g, x⟩, _, f', g', y⟩ := And.intro k l
  obtain ⟨Z, p, q, z⟩ := exists_fibre g f'
  refine ⟨Z, p ≫ f, q ≫ g', fun a m => ?_⟩
  rw [ENNReal.ofReal_add η0 δ0]
  exact ⟨(off_after ..).trans ((add_comm ..).trans_le (add_le_add (x a m).1 ((z a).1.trans (y a m).1))), (off_after ..).trans (add_le_add ((z a).2.trans (x a m).2) (y a m).2)⟩

theorem joins_of_scalar (z : Subring.center 𝕐.Ring) (mem : z.1 ∈ 𝕐.all.sec ↑(e - u)) (l : ∀ a ∈ S, off Rk (hit M (a + u) (a + e) z) ≤ .ofReal η) : Joins (M.twist u) (M.twist e) S η :=
  joins_of_hom (GrMod.homMk (fun a => ModuleCat.ofHom (hit M (a + u) (a + e) z)) fun a b _ m => ModuleCat.hom_ext <| LinearMap.ext fun v => by
    obtain ⟨s, k, rfl⟩ := Tests.Filtration.exists_of m
    have := Robustness.Compare.sectionAction_comm (M := M) (a := a + u) (b := a + e) (c := b + u) (u := b + e) z (by rwa [add_sub_add_left_eq_sub]) (Summit.Model.Over.mem_shift k u) (by abel) v
    simp only [hit, add_sub_add_right_eq_sub] at this; exact this) l

theorem joins_pi [Fintype ι] [DecidableEq ι] {M V : ι → GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {η : ι → ℝ} (k : ∀ l, Joins (M l) (V l) S (η l)) (pos : ∀ l, 0 ≤ η l) :
    Joins (Strong.piMod M) (Strong.piMod V) S (∑ l, η l) := by
  choose Z f g near using k
  have key {M : ι → _} (f : ∀ l, Z l ⟶ M l) (k : ∀ l, ∀ a ∈ S, off Rk ((f l).app a).hom ≤ .ofReal (η l)) :
      ∃ F : Strong.piMod Z ⟶ Strong.piMod M, ∀ a ∈ S, off Rk (F.app a).hom ≤ .ofReal (∑ l, η l) :=
    ⟨GrMod.homMk (fun a => ModuleCat.ofHom (.piMap fun l => ((f l).app a).hom)) fun a b x m => ModuleCat.hom_ext (LinearMap.ext fun v => funext fun l =>
      (congrArg ((f l).app b).hom (Pairs.pi_act (M := Z) m v l)).trans ((hom_act (f l) x _).trans (Pairs.pi_act (M := M) m (fun l => ((f l).app a).hom (v l)) l).symm)),
      fun a m => (Robustness.Link.off_pi Rk _).trans ((Finset.sum_le_sum fun l _ => k l a m).trans (ENNReal.ofReal_sum_of_nonneg fun l _ => pos l).ge)⟩
  obtain ⟨⟨F, x⟩, G, y⟩ := And.intro (key f (near · · · |>.1)) (key g (near · · · |>.2))
  exact ⟨_, F, G, fun a m => ⟨x a m, y a m⟩⟩

theorem rank_generated_le_pow_mul {ε N y} (k : HasSmallDefect M h n ε) (G : Products.GradedSubmodules M) (first : G.1 e = ⊤) (step : Weak.ample H u) (low : Weak.ample H (e - d • u)) (high : Cvx (n • h - (e + N • u)))
    (pole : Pairs.IsInverted b M y) : Rk ⊤ (G.1 (e + N • u + b)) ≤ (d + 2) ^ N * ε := by
  have cu : Cvx u := Weak.isConvex_of_ample step; have cl : Cvx (e - d • u) := Weak.isConvex_of_ample low
  obtain ⟨x, chart, -⟩ := 𝕐.all.params cu
  refine (Rk.triangle ..).trans (add_le_of_nonpos_of_le (le_add_self.trans (pole.2.2 (show Cvx (e + N • u) from (cl.add (cu.smul (d + N).cast_nonneg)).congr) rfl).le) ?_)
  rw [← Submodule.map_top, Rk.map_left]
  refine (Rk.anti_right (G.2 _ _ _)).trans ?_
  induction N with
  | zero => rw [zero_smul, add_zero, first, Rk.self]; exact zero_le
  | succ N ih =>
    have := Robustness.Compare.fills_le (a := e - d • u + N • u) (h := u) (x := (𝕐.all.cen u <| x ·)) G
    rw [show e - d • u + N • u + (d + 1) • u = e + (N + 1) • u by module, show e - d • u + N • u + d • u = e + N • u by module] at this
    grw [this, ih (high.add cu).congr, le_mul_of_one_le_of_le (one_le_pow₀ (a := (d + 2 : ENNReal)) (n := N) (le_add_left one_le_two)) (k ((Weak.ample H).add low (Products.Rough.convex_nsmul cu N))
      (high.add (cu.smul (d + 1).cast_nonneg)).congr step ((high.add cl).add (cu.smul (d + N).cast_nonneg)).congr (Products.Spans.divides_of_isChart _ chart))]
    exact le_of_eq (by ring)

theorem _root_.FormsAsCovers.Summit.Prime.Rays.Reads.joins [NeZero d] {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → Summit.Near.EvenSiteBaseChange 𝕐} {h : ∀ i, Deg (H i)} {ρ Q Z r s}
    {am : ∀ i, Transport.IsAmple (𝕐.all.rich (H i)) (h i)}
    (rank : Robustness.Ranks.IsRank 𝒰 (L := fun i => Robustness.Values.stage (h := h i) (𝕋 i) (am i) (Rays.bare 𝕐 (H i))) n ρ) (x : Rays.Reads (𝕋 := 𝕋) n η r 𝒰 h ρ Q)
    (y : Rays.Reads (𝕋 := 𝕋) n η s 𝒰 h ρ Z) (k : ∀ᶠ i in 𝒰, Joins (Q i) (Z i) (ray (h i) n) δ) (pos : 0 ≤ δ) : |r - s| ≤ 2 * (n * (n * (δ + η))) := by
  have key {i} {M Q N : GrMod (𝕐.all.deg (H i)) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)} (f : M ⟶ Q) (c : Generic.Casts Q N (Rays.bare 𝕐 (H i)) (h i) n η)
      (l : ∀ a ∈ ray (h i) n, off Rk (f.app a).hom ≤ .ofReal δ) : Generic.Casts M Q (Rays.bare 𝕐 (H i)) (h i) n δ := by
    have fin {a} (m : a ∈ Generic.window (Rays.bare 𝕐 (H i)) (h i) n) : elen (M.obj a) ≠ ⊤ := (Rays.elength_eq_rank_top_bot _).trans_ne <| ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨(Rays.elength_eq_rank_top_bot _).symm.trans_ne (c.finite m), ENNReal.ofReal_ne_top⟩)
      (finite_of_off (l a (by obtain ⟨j, m, rfl | ⟨_, ⟨⟩, -⟩⟩ := m; exact ⟨j, Finset.mem_Icc.1 m, rfl⟩))).1
    exact ⟨fin, .of f, fun j m => Rays.error_of_off (fin ⟨j, m, .inl rfl⟩) pos (l _ ⟨j, Finset.mem_Icc.1 m, rfl⟩)⟩
  have _ i : Nonempty (GrMod (𝕐.all.deg (H i)) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)) := ⟨Q i⟩
  obtain ⟨M, k⟩ := (Filter.skolem (α := fun i => GrMod (𝕐.all.deg (H i)) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ))).1 k
  have ⟨_, _, _, p⟩ := x; have ⟨_, _, _, q⟩ := y
  exact (x.back (Z := M) ((k.and p).mono fun _ ⟨⟨f, _, l⟩, c⟩ => key f c.1 (l · · |>.1))).unique rank (y.back ((k.and q).mono fun _ ⟨⟨_, f, l⟩, c⟩ => key f c.1 (l · · |>.2))) le_rfl le_rfl

end FormsAsCovers.Summit.Prime.StrongRankDescent
