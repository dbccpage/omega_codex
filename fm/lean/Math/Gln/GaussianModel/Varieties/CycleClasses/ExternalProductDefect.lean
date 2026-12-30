import Gln.GaussianModel.Varieties.CycleClasses.Segre
import Gln.GaussianModel.Varieties.CycleClasses.Family
import Gln.GaussianModel.Varieties.BlockProducts
import Gln.GaussianModel.Cohomology.Classes.Product.ExternalProductCriterion
import Gln.GaussianModel.Cohomology.Rank.GenericOperator

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open GaussianCohomology RamanujanBound RamanujanBound.Variety Function CategoryTheory Jets Finset TensorProduct

namespace Scalars
scoped instance : Norm Qbar := Neumann.trivialNorm _
scoped instance : Neumann Qbar := Neumann.of_divisionRing _
end Scalars

section
variable {k R R' N σ : Type} [Field k] [Ring R] [Algebra k R] [Ring R'] [Algebra k R'] [Ring N] [Algebra k N] (P : Pairing k R R' N)
  {U U' V G G' : Type} [AddCommGroup U] [Module R U] [AddCommGroup U'] [Module R U'] [AddCommGroup V] [Module R' V] [AddCommGroup G] [Module N G]
  [AddCommGroup G'] [Module N G'] {X Y : Variety k}

theorem isTensor_pi {ι : Type} [Fintype ι] {U G : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)] [∀ i, AddCommGroup (G i)] [∀ i, Module N (G i)]
    {l : R →+* N} {r : R' →+* N} {b : ∀ i, U i → V → G i} (h : ∀ i, IsTensor l r (b i)) : IsTensor l r fun (u : ∀ i, U i) v i => b i (u i) v := by
  classical
  have s (i u v) : Pi.single i (b i u v) = fun j => b j (Pi.single i u j) v := funext fun j => (Pi.apply_single (b · · v) (fun j => (h j).zero_left v) ..).symm
  refine ⟨⟨fun _ _ _ => funext fun i => (h i).add_left .., fun _ _ _ => funext fun i => (h i).add_right .., fun _ _ _ => funext fun i => (h i).smul_left ..,
    fun _ _ _ => funext fun i => (h i).smul_right ..⟩, fun T _ _ f c => ?_, fun A a z => ?_⟩
  · choose g e using fun i => (h i).lift T (fun u => f (Pi.single i u))
      ⟨by simp [Pi.single_add, c.add_left], by simp [c.add_right], by simp [Pi.single_smul, c.smul_left], by simp [c.smul_right]⟩
    exact ⟨∑ i, g i ∘ₗ .proj i, fun u v => by
      simpa [e, univ_sum_single] using (map_sum (AddMonoidHom.mk' (f · v) (c.add_left · · v)) (fun i => Pi.single i (u i)) univ).symm⟩
  · rw [← univ_sum_single z]
    exact sum_mem fun i _ => (h i).span (A.comap (.single N G i)) (fun u v => by simpa [s] using a _ v) _

variable [Norm R] [Neumann R] [Norm R'] [Neumann R'] [Norm N] [Neumann N]

theorem rdim_ker_eq_rdim_ker_mul {b : U → V → G} {b' : U' → V → G'} (h : IsTensor (P.left : R →+* N) (P.right : R' →+* N) b)
    (h' : IsTensor (P.left : R →+* N) (P.right : R' →+* N) b') (f : U →ₗ[R] U') (F : G →ₗ[N] G') (e : ∀ u v, F (b u v) = b' (f u) v) :
    rdim N F.ker = rdim R f.ker * rdim R' V := by
  obtain ⟨g, a⟩ := P.isTensor.lift _ _ h.toBilinear
  obtain ⟨g', a'⟩ := P.isTensor.lift _ _ h'.toBilinear
  let i := LinearEquiv.ofBijective g (P.isTensor.bijective h g a)
  have : F ∘ₗ i.1 = g' ∘ₗ P.tensorMap₂ f .id := P.hom_ext (by simp [i, a, a', e])
  have : F.ker.comap i.1 = (P.tensorMap₂ f.ker.subtype (.id (M := V))).range := by
    rw [← LinearMap.ker_comp, this, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 (P.isTensor.bijective h' g' a').1)]
    exact (P.exact_left V f.exact_subtype_ker_map).linearMap_ker_eq
  rw [← realModuleDim_congr (i.ofSubmodule' F.ker), this, ← P.realModuleDim_tensor]
  exact linearMapRealRank_of_injective (P.tensorMap_injective Subtype.val_injective injective_id)

variable [Fintype σ] [LinearOrder σ]

theorem exists_diffPart (M : X.Rep R) [Spaced M] (z : σ → X.Form) (g) (d : Finset σ → X.G) (e : ∀ T, g + ∑ j ∈ T, (z j).deg = d T) :
    ∃ D : Module.End R (∀ T, M.Part (d T)), (∀ c T, (D c T).val = diff M z (fun T => (c T).val) T) ∧ defect M z g = 2 * rdim R D.ker - rdim R (∀ T, M.Part (d T)) := by
  obtain rfl := funext e
  let i : (∀ T : Finset σ, M.Part (g + ∑ j ∈ T, (z j).deg)) →ₗ[R] Finset σ → M := ⟨⟨fun c T => (c T).val, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have inj : Injective i := fun _ _ e => funext fun T => Rep.Part.ext (congrFun e T)
  let D : Module.End R (∀ T : Finset σ, M.Part (g + ∑ j ∈ T, (z j).deg)) := ⟨⟨fun c T => ⟨_, diff_mem M z (i c) (fun T _ => (c T).2) T trivial⟩,
    fun a b => inj ((diff M z ∘ₗ i).map_add a b)⟩, fun r c => inj ((diff M z ∘ₗ i).map_smul r c)⟩
  refine ⟨D, fun _ _ => rfl, ?_⟩
  rw [(defect_eq ..).2, show chains M z g = i.range from le_antisymm (fun c h => ⟨fun T => ⟨c T, h T trivial⟩, rfl⟩) fun _ ⟨c, e⟩ T _ => e ▸ (c T).2,
    ← LinearMap.range_comp, show diff M z ∘ₗ i = i ∘ₗ D from rfl, LinearMap.range_comp, ← realModuleDim_congr (D.range.equivMapOfInjective i inj)]
  linarith [show rdim R i.range = _ from linearMapRealRank_of_injective inj, show _ + rdim R D.range = _ from realDim_ker_add_lrank D]

theorem defect_tensor (M : X.Rep R) (G : Y.Rep N) [Spaced M] [Spaced G] (b : M → V → G) (x : X.System σ) (f : Map Y X) (φ : X.G → Y.G)
    (hφ : ∀ g h, φ g + f.deg h = φ (g + h)) (mem : ∀ d (m : M.Part d) v, b m.1 v ∈ G.deg (φ d))
    (t : ∀ d, IsTensor (P.left : R →+* N) (P.right : R' →+* N) fun m v => (⟨_, mem d m v⟩ : G.Part (φ d)))
    (add : ∀ m m' v, b (m + m') v = b m v + b m' v) (smul : ∀ a m v, b (a • m) v = f.ring a • b m v) (g) :
    defect G (x.along f).form (φ g) = defect M x.form g * rdim R' V := by
  obtain ⟨D, a, e⟩ := exists_diffPart M x.form g _ fun _ => rfl
  obtain ⟨D', a', e'⟩ := exists_diffPart G (x.along f).form (φ g) (fun T => φ (g + ∑ j ∈ T, (x.form j).deg)) fun _ => by rw [← hφ, map_sum]; rfl
  have t := isTensor_pi fun T : Finset σ => t (g + ∑ j ∈ T, (x.form j).deg)
  rw [e, e', t.realModuleDim_eq_mul, rdim_ker_eq_rdim_ker_mul P t t D D' fun c v => funext fun T => Rep.Part.ext ?_]
  · ring
  simp only [a, a', kos_apply]
  exact ((map_sum (AddMonoidHom.mk' (b · v) (add · · v)) ..).trans (sum_congr rfl fun j _ => (map_zsmul ..).trans (congrArg _ (smul ..)))).symm

namespace Boxes
variable {P} {E : X.Rep R} {F : Y.Rep R'} {G : (X.prod Y).Rep N} {b} (h : P.Boxes E F G b)
include h

theorem dim (g g') : dim G (g, g') = dim E g * dim F g' := (h.part g g').realModuleDim_eq_mul

variable [Spaced E] [Spaced F]

theorem spaced : Spaced G := ⟨fun g => ⟨(h.part g.1 g.2).finite, (h.part g.1 g.2).projective⟩⟩

theorem defect_left (x : X.System σ) (g g') : defect G (x.along (X.fst Y)).form (g, g') = defect E x.form g * Class.dim F g' :=
  have := spaced h
  defect_tensor P E G (V := F.Part g') (fun m n => b m n.1) x (X.fst Y) (·, g') (fun _ _ => Prod.ext rfl (add_zero _)) (fun _ m n => h.mem m.2 n.2)
    (h.part · g') (fun _ _ _ => h.tensor.add_left ..) (fun _ _ _ => h.left ..) g

theorem defect_right (y : Y.System σ) (g g') : defect G (y.along (X.snd Y)).form (g, g') = defect F y.form g' * Class.dim E g :=
  have := spaced h
  defect_tensor P.symm F G (V := E.Part g) (fun n m => b m.1 n) y (X.snd Y) (g, ·) (fun _ _ => Prod.ext (add_zero _) rfl) (fun _ n m => h.mem m.2 n.2)
    (fun d => (h.part g d).symm) (fun _ _ _ => h.tensor.add_right ..) (fun _ _ _ => h.right ..) g'

end Boxes

variable (Y) in
abbrev plain : Y.Rep k := ⟨Y.O, Algebra.ofId .., fun c _ _ => Submodule.smul_mem _ c⟩

def plainPart (g) : (plain Y).Part g ≃ₗ[k] Y.deg g where
  toFun m := ⟨m.1, m.2⟩
  invFun m := ⟨m.1, m.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Y.Projective] : Spaced (plain Y) := ⟨fun g => Rep.Space.congr ⟨Module.Finite.iff_fg.2 (Y.fg_deg g), inferInstance⟩ (plainPart g).symm⟩

variable (k R) in
def scalars : Pairing k R k R := ⟨.id k R, Algebra.ofId k R, fun _ _ => (Algebra.commutes ..).symm⟩

theorem pullBox_tmul (M : X.Mod) (m a) : ((M.isBox Y.O).ofIso M.boxStructureSheafIso).equiv (m ⊗ₜ a) = (X.snd Y).ring a • (X.fst Y).toPull M m := by
  change HSMul.hSMul (α := (X.prod Y).A) ((X.snd Y).pullStructureSheafIso.hom ((X.snd Y).toPull Y.A a)) ((X.fst Y).toPull M m) = _
  rw [Map.pullStructureSheafIso_toPull]

omit [Norm R] [Neumann R] in
variable (Y) in
theorem exists_boxes_pull (M : X.Rep R) : ∃ b, (scalars k R).Boxes M (plain Y) (M.pull (X.fst Y)) b ∧ ∀ m a, b m a = (X.snd Y).ring a • (X.fst Y).toPull M m := by
  let μ := (M.isBox Y.O).ofIso M.boxStructureSheafIso
  let _ := Variety.Rep.instModuleCarrier (M.pull (X.fst Y))
  have := Variety.Rep.instIsScalarTowerCarrier (M.pull (X.fst Y))
  have k (m a) : μ.equiv (m ⊗ₜ a) = (X.snd Y).ring a • (X.fst Y).toPull M m := pullBox_tmul ..
  have act (r m a) : μ.equiv (M.act r m ⊗ₜ a) = (M.pull (X.fst Y)).act r (μ.equiv (m ⊗ₜ a)) := by rw [k, k, LinearMap.map_smul, Rep.act_toPull]
  refine ⟨fun m a => μ.equiv (m ⊗ₜ a), ⟨⟨⟨by simp [add_tmul], by simp [tmul_add], act, fun c m a => ?_⟩, fun T _ _ f h => ?_,
    fun A e => μ.equiv.surjective.forall.2 fun z => z.inductionOn e (by simp +contextual [add_mem])⟩, μ.smul_left, μ.smul_right, μ.mem⟩, k⟩
  · exact (congrArg _ (tmul_smul ..)).trans ((map_smul ..).trans (algebraMap_smul R c (μ.equiv (m ⊗ₜ a))).symm)
  obtain ⟨g, e⟩ : ∃ g : M.pull (X.fst Y) →+ T, ∀ m n, g (μ.equiv (m ⊗ₜ n)) = f m n :=
    ⟨(liftAddHom (.mk' (fun m => .mk' (f m) (h.2 m)) fun _ _ => AddMonoidHom.ext (h.1 _ _)) fun c m n =>
      (congrArg (f · n) (algebraMap_smul R c m).symm).trans ((h.3 ..).trans (h.4 c m n).symm)).comp μ.equiv.symm.toAddMonoidHom, fun _ _ => by simp⟩
  exact ⟨⟨g.toAddHom, fun x => μ.equiv.surjective.forall.2 fun z => show g ((M.pull _).act x _) = x • g _ from
    z.inductionOn (fun m a => by rw [← act, e, e]; exact h.3 ..) fun _ _ a b => by simp only [map_add, a, b, smul_add]⟩, e⟩

end

variable {X Y : Variety Qbar} {S T : Blocks} [e : Embedded X S] [e' : Embedded Y T]

variable (X Y) in
theorem exists_defect_box (N : Type) [Ring N] [Algebra Qbar N] [Norm N] [Neumann N] : ∃ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ {R R' : Type} [Ring R] [Algebra Qbar R] [Norm R] [Neumann R]
    [Ring R'] [Algebra Qbar R'] [Norm R'] [Neumann R'] {P : Pairing Qbar R R' N} {E : X.Rep R} {F : Y.Rep R'} [Spaced E] [Spaced F] {G b}, P.Boxes E F G b →
    ∀ u g h ε, (∀ a b : ℤ, |a| ≤ n → |b| ≤ n →
      defect E (e.axes (u ∘ .inl)).form (g + a • e.unit (u ∘ .inl)) * dim F (h + b • e'.unit (u ∘ .inr)) ≤ ε ∧
      defect F (e'.axes (u ∘ .inr)).form (h + b • e'.unit (u ∘ .inr)) * dim E (g + a • e.unit (u ∘ .inl)) ≤ ε) →
    defect G ((Embedded.prod (e := e) (e' := e')).axes u).form (g, h) ≤ C * ε := by
  obtain ⟨n, C, C0, H⟩ := exists_segre (R := N) (X := X.prod Y) (Fin (S.width + 1)) (Fin (T.width + 1)) (Fin ((S.prod T).width + 1))
  refine ⟨n, C, C0, ?_⟩
  intro R R' _ _ _ _ _ _ _ _ P E F _ _ G b B u g h ε l
  have := Boxes.spaced B
  choose p hp using S.axis_surjective
  choose q hq using T.axis_surjective
  refine H G ((e.axes (u ∘ .inl)).along (X.fst Y)) ((e'.axes (u ∘ .inr)).along (X.snd Y)) _
    (fun t => (p fun i => (S.prod T).axis t (.inl i), q fun i => (S.prod T).axis t (.inr i))) (fun i j => ?_)
    (Prod.ext (add_zero _).symm (zero_add _).symm) (fun t => ?_) _ _ fun a b x y => ?_
  · obtain ⟨t, k⟩ := (S.prod T).axis_surjective (Sum.rec (S.axis i) (T.axis j))
    exact ⟨t, by simp [System.along, Embedded.axes, Blocks.axes, hp, hq, k]⟩
  · simp only [System.along, Embedded.axes, Blocks.axes, hp, hq, map_prod, map_pow, Fintype.prod_sum_type, map_mul]
    congr! 3 <;> exact MvPolynomial.aeval_X ..
  · rw [show (g, h) + a • ((e.axes (u ∘ .inl)).along (X.fst Y)).deg + b • ((e'.axes (u ∘ .inr)).along (X.snd Y)).deg =
      (g + a • e.unit (u ∘ .inl), h + b • e'.unit (u ∘ .inr)) from Prod.ext (add_eq_left.2 (smul_zero b)) (congrArg (· + _) (add_eq_left.2 (smul_zero a))),
      Boxes.defect_left B, Boxes.defect_right B]
    exact l a b x y

end GaussianVarieties.Class
