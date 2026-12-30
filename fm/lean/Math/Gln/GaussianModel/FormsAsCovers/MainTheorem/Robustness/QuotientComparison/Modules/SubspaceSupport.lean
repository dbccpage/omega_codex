import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.MixedRelation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.GeneratedSpace

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix
open Summit.Near (EvenSiteBaseChange)
open Weak (Degrees Rows ample)
open Products.Rough (ex dm Finite' ex_map ex_eq ex_of_le ex_mono dim_submodule_mono dim_map_eq_sub_dim_inf_ker ex_triangle ex_nonneg ex_map_le ex_comap_le)
open CategoryTheory Finset
open RamanujanBound (GrMod)
open Submodule (span)
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Summit.Model.Over (mem_step)
open Free (comb)

variable {P K α : Type} [Divisors P] [OpField K] [Fintype α] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {e : Deg H} {U : Submodule Kᵐᵒᵖ (α → K)}

local notation "𝐡" => Tests.Space.polar H

theorem grow_inf (φ : K →+* K) {V} (u : U.FG) (v : Submodule.FG V) : grow φ (U ⊓ V) = grow φ U ⊓ grow φ V := by
  have w := saturated_iff_fg.1 ((saturated_iff_fg.2 u).inf (saturated_iff_fg.2 v))
  have le := (gc_grow (α := α) φ).monotone_l.map_inf_le U V
  have key (U V : Submodule Kᵐᵒᵖ (α → K)) : ex U V = dm U - dm (U ⊓ V) := (congrArg ENNReal.toReal (Rk.self_inf U V)).symm.trans (Products.Rough.ex_of_le inf_le_left)
  refine le.antisymm (saturated_iff_fg.2 (let ⟨W, e⟩ := Mx.exists_eq_img w; by rw [e, grow_img]; exact Mx.fg_img _) ?_)
  rw [← Rk.ofReal_real, ENNReal.ofReal_eq_zero]
  exact (Products.Rough.ex_of_le le).trans_le (by linarith only [(key ..).symm.trans ((ex_grow φ u v).trans (key ..)), dim_grow_of_fg φ u, dim_grow_of_fg φ w])

theorem _root_.FormsAsCovers.Summit.Robustness.Compare.LiesOn.inf {S} {W : Matrix α α K} (h : Compare.LiesOn S U) (sub : Set.range odd ⊆ S) (l : ∀ i j, Lies (.range odd) (W i j)) :
    Compare.LiesOn S (U ⊓ Mx.img W) := by
  classical
  obtain ⟨Q, k, e⟩ := h
  obtain ⟨J, rfl⟩ : ∃ J : Site ↪ Site, Set.range J = S := by
    obtain ⟨f⟩ : Nonempty (Site ≃ S) := Function.Embedding.antisymm (odd.codRestrict S fun _ => sub ⟨_, rfl⟩) (.subtype _)
    exact ⟨f.toEmbedding.trans (.subtype _), (f.surjective.range_comp _).trans Subtype.range_val⟩
  have pre {x : K} (l : Lies (.range J) x) : ∃ y, move J y = x := by
    obtain ⟨T, sub, count, l⟩ := l.exists_countable
    obtain ⟨g, h⟩ := Site.exists_extend (count.preimage J.injective) J.injective.injOn
    refine ⟨_, (move_eq J ((l.image g⁻¹).mono ?_) h).trans (smul_inv_smul ..)⟩
    rintro _ ⟨_, m, rfl⟩; obtain ⟨s, rfl⟩ := sub m
    rw [← h s m]; simpa
  choose Q' q using fun i j => pre (k i j)
  choose W' w using fun i j => pre ((l i j).mono sub)
  obtain ⟨R, r⟩ := Mx.exists_eq_img (saturated_iff_fg.1 ((saturated_iff_fg.2 (Mx.fg_img (.of Q'))).inf (saturated_iff_fg.2 (Mx.fg_img (.of W')))))
  refine ⟨R.map (moveHom J), fun _ _ => (QuaternionForms.lies_move J (Nominal.lies _)).mono (Set.image_subset_range ..), ?_⟩
  rw [Rk.closure_inf, ← e, le_antisymm (saturated_iff_fg.2 (Mx.fg_img W) (by simp)) (Rk.le_closure (Mx.img W)), ← grow_img, ← r, grow_inf _ (Mx.fg_img _) (Mx.fg_img _), grow_img, grow_img]
  exact congrArg₂ (Mx.img · ⊓ Mx.img ·) (Matrix.ext q) (Matrix.ext w)

theorem liesOn_of_keeps (J : Site ↪ Site) (k : ∀ c : K, ∀ v ∈ U, ev (move J c) • v ∈ U) : Compare.LiesOn (even '' .range J)ᶜ U := by
  have big (f : Site → Site) : Cardinal.mk ↑(Set.range (TestsBoundedBy.even <| f ·))ᶜ = .mk Site := (Cardinal.mk_set_le _).antisymm
    (Cardinal.mk_le_of_injective (f := fun s => ⟨TestsBoundedBy.odd s, by simp [TestsBoundedBy.even, TestsBoundedBy.odd]⟩) fun _ _ h => TestsBoundedBy.odd.injective (congrArg Subtype.val h))
  let i := (Equiv.ofInjective _ (J.trans TestsBoundedBy.even).injective).symm
  obtain ⟨γ, h⟩ := Cardinal.extend_function (i.toEmbedding.trans TestsBoundedBy.even)
    (Cardinal.eq.1 ((big J).trans ((big id).symm.trans (congrArg (fun s : Set Site => Cardinal.mk ↑sᶜ) (i.surjective.range_comp _).symm))))
  replace h s : γ (even (J s)) = even s := (h (i.symm s)).trans (congrArg even (i.apply_symm_apply s))
  have same (x : K) : (γ : 𝔖) • move even (move J x) = move even x := by
    obtain ⟨S, -, count, l⟩ := (Nominal.lies x).exists_countable
    obtain ⟨⟨g, a⟩, k, b⟩ := And.intro (Site.exists_extend count J.injective.injOn) (Site.exists_extend (count.image J) even.injective.injOn)
    rw [move_eq _ (QuaternionForms.lies_move J l) b, move_eq _ l a, ← mul_smul, ← mul_smul]
    exact (move_eq _ l fun s m => by simpa [a s m, b _ ⟨s, m, rfl⟩] using! h s).symm
  let : Consts K K := ⟨.id _⟩
  have : Serves K K := ⟨OpField.swaps⟩
  obtain ⟨Q, e⟩ := Compare.exists_off (C := K) (Compare.saturated_closure U) γ fun c => by
    erw [inv_smul_eq_iff.2 (same c).symm]
    change Rk.closure U ≤ (Rk.closure U).comap (Module.toModuleEnd Kᵐᵒᵖ (α → K) (ev (move J c)))
    rw [← Rk.closure_comap]; exact Rk.closure_mono (k c)
  refine ⟨_, fun i j => ((lies_range_odd_oddEmbedding (Q i j)).image _).mono ?_, e⟩
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨_, ⟨s, rfl⟩, e⟩
  exact Set.disjoint_range_iff.1 disjoint_halves s t ((h s).symm.trans (γ.eq_symm_apply.1 e))

set_option maxHeartbeats 1600000 in
theorem Bed.exists_lying (Γ : Bed H 𝕋) (good : Γ.G e) (c : IsConvex e.1) {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {ι} (of : Γ.R.IsRowMatrixModel M' ι) (p : M' ⟶ M) :
    ∃ (A : Space H 𝕋) (Z : Rel (M.twist e) A.R), (∀ ⦃a S U⦄, Set.range odd ⊆ S → Compare.LiesOn S ((Submodule.comap (p.app (a + e)).hom U).map (ι (a + e))) →
      Compare.LiesOn S (fwd (Z.row a) U)) ∧ Generated A.R ∧ ∀ ⦃a⦄, ample H a → Rk (A.whole a) (Z.image ⊤ a) = 0 ∧ Rk (bwd (Z.row a) ⊥) ⊥ = 0 ∧
      (Products.GradedSubmodules.map p (Products.GradedSubmodules.gen (a := e) ⊤)).1 (a + e) ≤ bwd (Z.row a) ⊤ ∧ A.R.dim a ≤ Γ.R.dim (a + e) ∧
      ∀ ⦃v ω⦄, IsConvex v.1 → Hall Γ.R (a + e) v ω → A.R.Kernels a v ω ∧ ∀ ε > 0, Gen A.R a (a + v) (ω + ε) (Γ.R.dim (a + e + v)) := by
  choose Q o img fix using Γ.exists_odd (e := e)
  have up {a} (g : ample H a) : Γ.G (a + e) := add_comm e a ▸ Γ.G.add good (Weak.isConvex_of_ample g)
  have st {a b : Deg H} {s} (m : s ∈ Y.all.sec ↑(b - a)) : Q b * (Γ.R.act a b s * Q a) = Γ.R.act a b s * Q a := Summit.Model.mulVec_ext fun w => by
    simpa only [← mulVec_mulVec] using! fix b _ (Γ.spanned_mem m ((img a).le ⟨w, rfl⟩))
  have gen : Generated (part Γ.R up st) := by
    rintro a _ g x p low rfl chart _ ⟨w, rfl⟩
    by_cases q : ample H (a + g); swap; simp [Rows.off _ _ (q ·.2)]
    rw [Mx.lin_apply, part_act q q, ← mulVec_mulVec]
    refine Γ.spanned_le ((saturated_iff_fg.2 (Submodule.fg_iSup _ fun _ => Mx.fg_img _)).comap (Mx.lin (Γ.R.act _ _ 1))) (fun s m u => ?_) ((img _).le ⟨w, rfl⟩)
    obtain ⟨t, n, rfl⟩ := Summit.Near.exists_sum_chart chart low (s := s) (by convert m using 2; push_cast; module)
    replace n i : t i ∈ Y.all.sec ↑(a + e - e) := by simpa using n i
    have k i := mem_shift (mem_step (Y.mem_of_isChart chart i) a) e
    rw [Submodule.mem_comap, Mx.lin_apply, mulVec_mulVec, Γ.R.one_mul m, Γ.R.sum fun i => Y.all.mul_mem_sub (n i) (k i), sum_mulVec]
    exact Submodule.sum_mem_iSup fun i => ⟨Γ.R.act e _ (t i) *ᵥ u, by rw [Mx.lin_apply, part_act p q, ← mulVec_mulVec, fix _ _ (Γ.act_mem (n i) u), mulVec_mulVec, Γ.R.mul (up p) (n i) (k i)]⟩
  have hall {a} (g : ample H a) ω (p : ω > 0) : ∃ δ > (0 : ℝ), ∀ x ∈ Set.Icc (-δ) δ, ∀ θ ∈ Set.Ioc 0 δ, ample H (a + x • 𝐡) ∧ Hall Γ.R (a + x • 𝐡 + e) (θ • 𝐡) ω := by
    obtain ⟨δ, δ0, k⟩ := Γ.hall ((ample H).add g c) ω p
    obtain ⟨η, low, z, l⟩ := (((ample H).down g).and (Ioc_mem_nhdsGT δ0)).exists
    refine ⟨η, z, fun x m θ i => ⟨?_, add_right_comm a e _ ▸ k x ⟨by linarith [m.1], m.2.trans l⟩ θ ⟨i.1, i.2.trans l⟩⟩⟩
    convert (ample H).add (v := (x + η) • 𝐡) low (Divisors.smul_mem (by linarith [m.1]) H.2) using 1; rw [Summit.Model.Over.lower]; module
  have thick {a ε} (g : ample H a) (p : 0 < ε) := gen.thick g p fun ω p => (hall g ω p).imp fun _ => .imp_right fun k x m θ i =>
    kernels_part (k x m θ i).2.unit (k x m θ i).1 (Divisors.smul_mem i.1.le H.2)
  let A : Space H 𝕋 := {
    n := _, R := part Γ.R up st
    smul γ m := part_smul o (Γ.smul γ (mem_shift m e))
    const _ _ := part_const (Γ.const ..)
    upper g p := (thick g p).mono fun _ k => k _ (.head _)
    lower g p := (thick g p).mono fun _ k => by simpa only [sub_add_cancel] using k _ (.tail _ (.head _))
    gen {a ε} g p := by
      obtain ⟨δ, δ0, k⟩ := hall g _ (half_pos p)
      filter_upwards [Ioc_mem_nhdsGT δ0] with θ i
      specialize k (-θ) ⟨neg_le_neg i.2, by linarith [i.1]⟩ θ i
      rw [show a + -θ • 𝐡 = a - θ • 𝐡 by module] at k
      exact ⟨_, add_halves ε ▸ gen_part o k.2 k.1 (Divisors.smul_mem i.1.le H.2) (sub_add_cancel ..) (half_pos p)⟩ }
  let S a : Submodule 𝕋.base.Cᵐᵒᵖ (M'.obj (a + e)) := (A.whole a).comap (ι (a + e))
  have mem {a w} (g : ample H a) : w ∈ S a ↔ ι _ w ∈ Γ.spanned e (a + e) := by
    change _ ∈ Mx.img ((part Γ.R up st).act a a 1) ↔ _
    rw [part_act g g, Mx.img_mul, img]
    exact ⟨fun ⟨_, m, k⟩ => k ▸ Γ.spanned_mem (Γ.R.one _) m, fun m => ⟨_, m, (of.shows (up g)).fix w⟩⟩
  let Z : Rel (M.twist e) A.R := ⟨fun a => (S a).map (.prod (p.app _).hom (ι _)), by
      rintro a _ _ ⟨w, ⟨u, k⟩, ⟨⟩⟩; exact (congrArg _ k.symm).trans (((mulVec_mulVec ..).trans (congrArg (· *ᵥ u) (A.R.mul_one (A.R.one a)))).trans k),
    by
      rintro a b s _ _ g g' m ⟨w, i, ⟨⟩⟩
      have k := of.comm (up g) (up g') (mem_shift m e) w
      rw [add_sub_add_right_eq_sub] at k
      refine ⟨_, (mem g').2 (k ▸ Γ.spanned_mem (mem_shift m e) ((mem g).1 i)), Prod.ext (Products.Rough.hom_act p ..) (k.symm.trans ?_)⟩
      change _ = (part Γ.R up st).act a b s *ᵥ ι _ w
      rw [part_act g g', ← mulVec_mulVec, fix _ _ ((mem g).1 i)]⟩
  refine ⟨A, Z, fun a T U sub l => Set.mem_of_eq_of_mem (s := {V | Compare.LiesOn T V}) (le_antisymm
    (fun _ m => by obtain ⟨_, n, w, i, ⟨⟩⟩ := mem_fwd.1 m; exact ⟨⟨w, n, rfl⟩, i⟩) (by rintro _ ⟨⟨w, m, rfl⟩, i⟩; exact mem_fwd.2 ⟨_, m, w, i, rfl⟩))
    (l.inf sub (A.toAction.odd_one (A.R.one a))),
    gen, fun a g => ⟨?_, ?_, ?_, by rw [Rows.dim, part_act (R := Γ.R) g g]; exact Mx.rk_mul_le_left .., fun v ω c k => ⟨kernels_part (up := up) (st := st) k.unit g c, fun _ => gen_part (up := up) (st := st) o k g c rfl⟩⟩⟩
  · refine le_zero_iff.1 ((Rk.anti_right (Y' := A.whole a ⊓ (ι _).range) ?_).trans ((Rk.self_inf ..).trans_le ((Rk.mono_left ?_).trans_eq (of.shows (up g)).dense)))
    · rintro _ ⟨m, w, rfl⟩; exact mem_fwd.2 ⟨_, trivial, w, m, rfl⟩
    rw [Space.whole, part_act (R := Γ.R) g g]; exact Mx.img_mul_le _ _
  · refine le_zero_iff.1 ((Rk.mono_left (X' := (ι (a + e)).ker.map (p.app _).hom) fun w m => ?_).trans ((Rk.map_bot ..).trans_le ((Rk.anti_right bot_le).trans_eq (of.shows (up g)).ker)))
    obtain ⟨_, z, u, -, ⟨⟩⟩ := mem_relationPreimage_iff.1 m
    exact ⟨u, z, rfl⟩
  rintro _ ⟨w, m, rfl⟩
  refine mem_relationPreimage_iff.2 ⟨_, trivial, w, (iSup₂_le fun x m => ?_ : _ ≤ S a) m, rfl⟩
  rintro _ ⟨u, -, rfl⟩
  rw [mem g, ← Tests.Filtration.of_value m]
  exact of.comm good (up g) (Tests.Filtration.value_mem m) u ▸ Γ.act_mem (Tests.Filtration.value_mem m) _

end FormsAsCovers.Summit.Robustness.Values
