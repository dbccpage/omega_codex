import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Charts
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.SplitTorus
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Convergence
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.ChartIndependence
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericFibre.FilledFibres
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ergodic.Main

noncomputable section
namespace SteinbergForms.Canonical.Approach
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology MeasureTheory Filling
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N}
  {X : Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} [IsRich E'] [IsRich Fn] [SteinbergRankThree.Datum] (A : Approach X 𝒱) {ι : Type} [Finite ι] {S : Set Position}

namespace Limit
variable {A} (L : A.Limit) (s : Φ) (f : Position ≃ₜ Position) {Z : A.Side}

theorem sampled : Sampled X.coord fun _ : Unit => L.gauss.twist s f := by
  obtain ⟨⟨r, plain⟩, t, fix⟩ := And.intro (X.onto (hecke 𝔰 A.G A.kind * A.sym)) (A.G.c.exists_fixes_sl (CM.splits_torus (Finset.mem_singleton_self _) A.large) 0)
  have h := (L.imitates plain (X.hasSpecialPoints _) (t := (Types.unlift A.G.c).symm (1, t)) (by rwa [ContinuousMulEquiv.apply_symm_apply])).1
  have := X.sampled (I := Unit) (𝒢 := fun _ => L.gauss) ((X.change _).sampled (Base.zeroEntropy 𝓜)
    (Position.isOpenQuotientMap.surjective.forall.2 fun g => ⟨g, fun _ => h g⟩)) (s * r⁻¹) f
  rwa [inv_mul_cancel_right] at this

theorem homogeneous {x} (h : 𝔰.HasValues x) :
    ((X.change h).funs (L.gauss.twist s (.refl _))).Homogeneous L.fibre.gauss.mean L.gauss.pos Position.haar (Types.place A.G.c ∘ Cover.Points.flip) := by
  obtain ⟨⟨r, plain⟩, t, fix⟩ := And.intro (X.onto (hecke 𝔰 A.G A.kind * A.sym)) (A.G.c.exists_fixes_sl (CM.splits_torus (Finset.mem_singleton_self _) A.large) 0)
  have h := (L.imitates plain (X.hasSpecialPoints _) (t := (Types.unlift A.G.c).symm (1, t)) (by rwa [ContinuousMulEquiv.apply_symm_apply])).2
  have sub (r s) : (Set.range fun l y => L.gauss.val y (𝓕.act r (X.coord l))) ⊆ .range fun l y => L.gauss.val y (𝓕.act s (X.coord l)) :=
    Set.range_subset_iff.2 fun l => ⟨(l.1, Crossing.Fibres.relabel (X.L.proj (r * s⁻¹)) l.2), by simp only [← X.act_coord', ← Action.mul_apply, inv_mul_cancel_right]⟩
  convert h using 1
  unfold Types.Change.funs; congr 1; exact (sub s r).antisymm (sub r s)

variable [𝓜.S.Generating]

abbrev coverings : L.sequence.Coverings 𝓜.v (A.widths s) := ⟨fun i => (A.mapping s (L.π i)).cover, fun _ => Mapping.pulls _, fun _ => rfl, fun _ => rfl, rfl⟩

theorem val_coverings (x) (B : Fn.Sub ι) : (L.coverings s).val L.fibre x B = L.gauss.val x (𝓕.act s B) := by
  rw [val_eq]; exact congrArg L.V.lim (funext fun _ => (Mapping.emb_onField ..).trans congr($(A.map_mapping ..) B))

def const : PartialFieldEmb 𝓜.v.const L.V.K := (𝓕.const.transfer (L.gauss.emb.comp (𝓕.base s))).restrict 𝓜.const_eq.le

omit [IsRich E'] [IsRich Fn] [𝓜.S.Generating] in
theorem const_eq (B : E'.Sub ι) : L.const s (𝓕.const B) = L.gauss.emb (𝓕.base s B) := 𝓕.const.transfer_apply (L.gauss.emb.comp (𝓕.base s)) (X := B)

theorem isMatch {x} (h : 𝔰.HasValues x) : Matches (X.change h) (L.coverings s) (L := L.fibre) (L.gauss.twist s (.refl _)) (L.const s) where
  frames := 𝓜.frames_eq
  field := 𝓜.field_eq
  const := 𝓜.const_eq
  mean := rfl
  val x B := (L.val_coverings s x B).symm
  sampled := L.sampled s _
  space N m := by
    obtain ⟨B, -, e⟩ := 𝓜.const_eq.le (𝓜.v.const_space m)
    rw [← e]
    refine (L.const_eq s B).trans ((L.gauss.val_const L.fibre.gauss.mean.nonempty.some _).symm.trans ?_)
    rw [← 𝓕.act_const, val_eq]
    exact congrArg L.V.lim (funext fun i => (congr($(A.map_mapping s ..) _)).symm.trans ((A.mapping s _).map_const _ (𝓜.const_eq.ge (𝓕.const.range_self B))))
  dominates a b e _ _ B _ Y := by
    simp only [val_coverings]
    have : (L.gauss.twist s (.refl _)).mean.IsMean := inferInstanceAs L.fibre.gauss.mean.IsMean
    exact (L.sampled s (.refl _)).excess_le_gaussMean_excess (p := ()) a (b.after (.id _) fun _ _ _ => 𝓜.field_eq.ge trivial)
      (fun B => (e (𝓜.const_eq.ge (𝓕.const.range_self B))).trans (congrArg _ (L.const_eq s B))) B Y

abbrev target := (L.coverings s).maps.target L.fibre

abbrev twinned : (L.chart s).Twinned := ⟨L.target s, funext (L.div_eq s) ▸ (L.coverings s).maps.packs L.fibre⟩

theorem steady : Map.Steady (L.coverings s).map where
  size := ⟨![1, A.ratio], fun i => funext <| Fin.forall_fin_two.2 ⟨(A.fibre _).Y.size_zero, by
    obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_floor (n := 4) (L.large i))
    rw [Nat.floor_eq_iff (A.M_pos _).le] at e
    exact Graph.Circle.size (Y := (A.fibre (L.π i)).Y) (m := k + 3) (M := A.M (L.π i)) (by simpa [Cover.Points.step] using A.onCircle (L.π i))
      (by push_cast at e ⊢; constructor <;> linarith) (by omega)⟩⟩
  act := ⟨fun b => (𝓕.scaling s).aut.symm (Filling.Map.toModel A.G.c (1, b)), (map_continuous _).comp (A.continuous_toModel.comp (by fun_prop)), fun _ _ => A.act_mapping ..⟩
  mixes γ p := by
    obtain ⟨k, g, h⟩ := Filling.Ergodic.exists_mixes (d := Cover.Points.flip.toMonoidHom.comp A.G.c.𝔭.diag) (DirectFactor.fst.gap _) (half_pos p)
    exact ⟨k, _, (Set.finite_range fun j => (𝓕.scaling s).aut.symm (Filling.Map.toModel A.G.c (g j, 1))).isCompact, fun i =>
      ⟨g, fun D => (A.fibre (L.π i)).Y.toric.vertex_zero ▸ (A.fibre _).stationary.mixes (A.fibre _).irreducible h p 1 0 D, fun j => ⟨j, (A.act_mapping ..).symm⟩⟩⟩

end Limit
end SteinbergForms.Canonical.Approach
