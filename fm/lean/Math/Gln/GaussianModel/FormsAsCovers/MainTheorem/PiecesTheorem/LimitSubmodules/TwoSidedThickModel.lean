import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Saturation

noncomputable section
namespace FormsAsCovers.Summit.Model.Over
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology RamanujanBound RamanujanBound.Axes
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {a b v : Deg H} {w ε : ℝ}

local notation "𝐡" => Tests.Space.polar H

def IsSlight (M : Y.Mod H) : Prop := ∀ a : Deg H, Tendsto (fun t : _ × _ × _ => loss M (t.1 + a) (t.2.1 + a) t.2.2) (Y.slight H) (𝓝 0)

structure IsTaut (M : Y.Mod H) : Prop extends IsPlain M where
  slight : IsSlight M

theorem Sheaf.exists_slight (E : Y.Sheaf H) : ∃ (N : Y.Mod H) (f : E.M ⟶ N), (∀ a : Deg H, IsConvex a.1 → IsIso (f.app a)) ∧
    (∀ a, elen (N.obj a) ≠ ∞) ∧ IsSlight N := by
  obtain ⟨K, u, i, s, -⟩ := AxesMap.exists_local (𝔸' := Y.all.axes H) (𝔸 := Y.all.axes H)
    ⟨.id _, .id _, fun _ _ => id, (Y.all.axes H).central, fun i => ⟨1, Ideal.subset_span ⟨i, (pow_one _).symm⟩⟩⟩ ((HomologicalComplex.single _ (.up ℤ) 0).obj E.M)
  have : IsIso (((Y.all.axes H).Q _).map u) := (isIso_Q_iff _).2 fun j => (i j).imp negligible_of_torsion negligible_of_torsion
  have e : E.cx.obj ≅ _ := @asIso _ _ _ _ _ this
  have fin := (E.isThickCx.areThick e s 0 (⊤ : Filter Unit)).1
  refine ⟨_, (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 E.M).inv ≫ HomologicalComplex.homologyMap u 0, fun a c => ?_,
    fin, fun a => (E.isThickCx a 0).congr fun _ => by rw [loss_eq (fin _) (fin _), ← isoError_model e (.refl _) (s _) (s _), add_sub_add_right_eq_sub]⟩
  have : IsIso ((GrMod.eval _ _ a).map (HomologicalComplex.homologyMap u 0)) := (NatIso.isIso_map_iff (ShortComplex.homologyFunctorIso (GrMod.eval _ _ a))
    ((HomologicalComplex.shortComplexFunctor _ _ 0).map u)).1 ((GradedComplexes.saturated_iff_of_isoMod i (s a)).1 (E.regular a c) 0)
  exact IsIso.comp_isIso' ((GrMod.eval _ _ a).mapIso (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 E.M)).isIso_inv this

theorem Sheaf.exists_taut (E : Y.Sheaf H) : ∃ (N : Y.Mod H) (f : E.M ⟶ N), (∀ a : Deg H, IsConvex a.1 → IsIso (f.app a)) ∧ IsTaut N := by
  obtain ⟨M, f, i, old, thick⟩ := E.exists_slight
  have reg := E.regular.of_iso f i
  obtain ⟨Q, g, zero, all, onto, j⟩ := reg.exists_reduced fun a c => (E.plain.isOver a).of_iso f (i a c)
  have fin a := (all a).finite
  have emb : Embeds Q := (reg.of_iso g j).embeds fun a => (onto a).forall.2 fun v z => zero a v fun b c x =>
    ((ConcreteCategory.isIso_iff_bijective _).1 (j b c)).1 (congr($(g.comm a b x) v).trans ((z b c x).trans (map_zero _).symm))
  obtain ⟨N, k, same, space, lies, null⟩ := exists_hull fin
  have plain : IsPlain N := ⟨space, fun a => lies a (all a)⟩
  have two (a : Deg H) (c : IsConvex a.1) : IsIso ((f ≫ g).app a) := IsIso.comp_isIso' (i a c) (j a c)
  have iso (a : Deg H) (c : IsConvex a.1) : IsIso (((f ≫ g) ≫ k).app a) := IsIso.comp_isIso' (two a c) <| by
    have := two a c
    have := E.plain.space a
    have : IsLat Y.C (Q.obj a) := .of_equiv (asIso ((f ≫ g).app a)).toLinearEquiv.symm
    exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨LinearMap.ker_eq_bot.1 (le_bot_iff.1 (QuaternionForms.saturated_bot (null a).1)),
      LinearMap.range_eq_top.1 (top_unique (saturated_iff_fg.2 (Submodule.fg_range _) (null a).2))⟩
  refine ⟨N, _, iso, plain, fun a => ?_⟩
  obtain ⟨n, c⟩ := (Tests.Space.eventually_convex (a - 𝐡)).exists
  refine squeeze_zero' (.of_forall fun _ => by unfold loss; positivity) (hasBasis_slight.eventually_iff.2 ⟨1, one_pos, fun ⟨p, q, s⟩ ⟨(x : Slight 1 p), (y : Slight 1 q), _⟩ => ?_⟩)
    (by simpa using (thick a).add ((thick (n • 𝐡 + a)).const_mul (d + 1 : ℝ)))
  replace x : IsConvex (n • 𝐡 + (p + a)).1 := (show n • 𝐡 + (a - 𝐡) + ((1 : ℝ) • 𝐡 + p) = n • 𝐡 + (p + a) by module) ▸ c.add x.1
  replace y : IsConvex (n • 𝐡 + (q + a)).1 := (show n • 𝐡 + (a - 𝐡) + ((1 : ℝ) • 𝐡 + q) = n • 𝐡 + (q + a) by module) ▸ c.add y.1
  dsimp only
  rw [add_left_comm p, add_left_comm q]; generalize p + a = p, q + a = q at x y
  have ker := emb.ker_le (v := q - p) fin x s
  rw [add_assoc, add_sub_cancel, dim_of_iso g (j _ x), reach_of_iso g (j _ x) (j _ y)] at ker
  have coker : Rk ⊤ (mul Q p q s).hom.range ≤ Rk ⊤ (mul M p q s).hom.range :=
    (Rk.comap_eq (f := (g.app q).hom) (onto q) ..).ge.trans (Rk.mono le_top (by rintro _ ⟨v, rfl⟩; exact ⟨_, (map_mul_apply g v).symm⟩))
  replace coker := ENNReal.toReal_mono (Rk_row_ne_top (old q) _ _) coker
  rw [coker_eq (fin q), coker_eq (old q)] at coker
  simp only [loss_eq (plain.isOver _).finite (plain.isOver _).finite, loss_eq (old _) (old _), same.dim, same.reach]
  nlinarith [reach_le_left (b := q) (s := s) (old p), reach_le_right (a := n • 𝐡 + p) (s := s) (old (n • 𝐡 + q)), d.cast_nonneg (α := ℝ)]

namespace IsTaut
variable (h : IsTaut M)
include h

theorem loss_eq (a b s) : loss M a b s = dim M a + dim M b - 2 * reach M a b s := Over.loss_eq (h.isOver a).finite (h.isOver b).finite

theorem thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M := fun a _ p => (hasBasis_slight.eventually_iff.1 ((h.slight a).eventually_le_const p)).imp fun δ ⟨z, k⟩ =>
  ⟨z, .of_forall fun _ θ o t m n => by
    convert @k ((-θ) • 𝐡, (0 : ℝ) • 𝐡, t) ⟨slight_smul (by grind), slight_smul (by grind), by simpa using! m, n⟩ using 2 <;> dsimp only <;> module⟩

theorem eventually (a : Deg H) (c : IsConvex v.1) (p : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, Kernels M a (θ • v) ε ∧ |dim M (a + θ • v) - dim M a| ≤ ε := by
  obtain ⟨δ, z, k⟩ := hasBasis_slight.eventually_iff.1 ((h.slight a).eventually_le_const p)
  filter_upwards [self_mem_nhdsWithin, eventually_slight v z] with θ (pos : 0 < θ) small
  replace k (s) (m : s ∈ Y.all.sec ↑(θ • v)) (u : IsUnit s) :=
    @k ((0 : ℝ) • 𝐡, θ • v, s) ⟨slight_smul (by grind), small, by simpa using! m, by simpa [isUnit_iff_rank.1 (u.map Y.fn)] using z.le⟩
  simp only [show (0 : ℝ) • 𝐡 + a = a by module, add_comm (θ • v) a, h.loss_eq] at k
  have l (s) := And.intro (reach_le_left (b := a + θ • v) (s := s) (h.isOver a).finite) (reach_le_right (a := a) (s := s) (h.isOver (a + θ • v)).finite)
  obtain ⟨s, m, u⟩ := Y.exists_central (Divisors.smul_mem pos.le c)
  exact ⟨fun s m u => by linarith [k s m u, (l s).2], abs_le.2 (by constructor <;> linarith [k s m u, (l s).1, (l s).2])⟩

theorem steady (a) : IsSteady M a := ⟨h.1, fun a _ p => (h.eventually a (v := 𝐡) H.2 p).mono fun _ => And.left,
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ p => (h.eventually a (v := 𝐡) H.2 p).mono fun _ => And.right⟩

theorem of_reach (p : IsPlain N) (e : ∀ a b s, reach N a b s = w * reach M a b s) : IsTaut N := ⟨p, fun a => (mul_zero w ▸ (h.slight a).const_mul w).congr fun _ => by
  simp only [h.loss_eq, Over.loss_eq (p.isOver _).finite (p.isOver _).finite, ← reach_one, e]; ring⟩

end FormsAsCovers.Summit.Model.Over.IsTaut
