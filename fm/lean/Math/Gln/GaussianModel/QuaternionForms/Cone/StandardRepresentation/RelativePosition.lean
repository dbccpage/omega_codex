import Gln.GaussianModel.QuaternionForms.Cone.StandardRepresentation.Lattice
import Gln.GaussianModel.QuaternionForms.Position.Theorems
import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.Cover

noncomputable section
namespace QuaternionForms.Half
open GaussianFoundations.Laurent Set Function Filter MeasureTheory Quaternion
open Periods (far_apart agrees_iff)
variable {A D E E' R R' ι : Type} [VField A] [VComplete A] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling A D}
  [VField E] [VField E'] [NRing R] [NRing R'] {t : ℝ} {j : E →ₒ E'} {e : Const A →ᵣ 𝒪 E} {ρ ρ' : Act (𝒪 A) (𝒪 E)} {d : Const A →ᵣ R} {d' : Const A →ᵣ R'}

instance cGroup_S3 : CGroup S3 := {}

def dir : ℍˣ →* S3 := .mk' (fun a => ⟨‖a.1‖⁻¹ • a.1, by simp [norm_smul]⟩) fun a b => Subtype.ext (by simp [smul_smul])

@[fun_prop] theorem continuous_dir : Continuous dir := .subtype_mk (.fun_smul (.fun_inv₀ (by fun_prop) (by simp)) Units.continuous_val) _

variable (S) in
structure Ref where
  disc : Disc S
  Y : Shape D
  obeys : disc.Obeys Y
  rigid : Y.Rigid

namespace Ref
variable (W : Ref S) {x y z : Point d} {p : Pt R}

open Classical in
def relPt (p : Pt (ConfigurationRing A (Fin 2))) : S3 :=
  if h : ∃ a : Fin 2 → ℍˣ, W.disc.PlacesAt W.Y (ConfigurationRing.var A) p (a ·) then (dir (h.choose 0))⁻¹ * dir (h.choose 1) else 1

def rel (x y : Point d) (p : Pt R) : S3 := W.relPt (p.comap (ConfigurationRing.lift ![x, y]))

theorem relPt_eq {p} {a : Fin 2 → ℍˣ} (h : W.disc.PlacesAt W.Y (ConfigurationRing.var A) p (a ·)) : W.relPt p = (dir (a 0))⁻¹ * dir (a 1) := by
  rw [relPt, dite_eq_left ⟨a, h⟩]
  generalize_proofs k
  obtain ⟨g, e⟩ := h.unique k.choose_spec W.rigid
  have (i : Fin 2) : dir (k.choose i) = g * dir (a i) := Subtype.ext (by simp [dir, e])
  simp [this, mul_assoc]

@[fun_prop] theorem measurable_rel : Measurable (W.rel x y) := by
  have : SecondCountableTopology ℍˣ := Units.isEmbedding_val₀.secondCountableTopology
  have key {C} (c : IsClosed C) : MeasurableSet {p | ∃ a : Fin 2 → ℍˣ, W.disc.PlacesAt W.Y (ConfigurationRing.var A) p (a ·) ∧ (dir (a 0))⁻¹ * dir (a 1) ∈ C} := by
    obtain ⟨K, c, e⟩ := (isSigmaCompact_univ.of_isClosed_subset ((W.disc.isClosed_places (ι := Fin 2) W.Y).inter
      (c.preimage (f := fun z => (dir (z.2 0))⁻¹ * dir (z.2 1)) (by fun_prop))) (subset_univ _)).image continuous_fst
    convert MeasurableSet.iUnion fun n => (c n).measurableSet
    rw [e]; ext; simp
  refine .comp (measurable_of_isClosed fun C c => ?_) (Pt.continuous_comap _).measurable
  convert (key c).union ((key isClosed_univ).compl.inter (.const (1 ∈ C))) using 1
  ext p
  by_cases h : ∃ a : Fin 2 → ℍˣ, W.disc.PlacesAt W.Y (ConfigurationRing.var A) p (a ·)
  · obtain ⟨a, h⟩ := h
    exact ⟨fun m => .inl ⟨a, h, W.relPt_eq h ▸ m⟩, Or.rec (fun ⟨_, k, m⟩ => show W.relPt p ∈ C from W.relPt_eq k ▸ m) fun n => (n.1 ⟨a, h, trivial⟩).elim⟩
  · simp [relPt, not_exists.1 h]

theorem rel_eq {x : ι → Point d} {φ : R →ᵣ 𝒪 E} {a : ι → ℍˣ} (h : W.disc.Places W.Y (fun i => (x i).map φ) (a ·)) (i j) :
    W.rel (x i) (x j) φ.pt = (dir (a i))⁻¹ * dir (a j) :=
  W.relPt_eq (a := a ∘ ![i, j]) <| (h.comp ![i, j]).of_pt <| by
    rw [← ConfigurationRing.comp_lift, ConfigurationRing.lift_var_eq_id]
    refine Eq.trans (b := ((ConfigurationRing.lift ![x i, x j]).comp (.id _) |> φ.comp).pt) (Pt.pt_hom (φ.comp (ConfigurationRing.lift ![x i, x j])).pt) (congrArg NHom.pt ?_)
    ext k a : 1; · simp
    fin_cases k <;> simp

theorem exists_places (x : ι → Point d) (h : ∀ i, Good (x i) p) : ∃ a : ι → ℍˣ, W.disc.PlacesAt W.Y x p (a ·) := by
  rw [← p.pt_hom] at h
  simp only [Good, Point.depthAt_pt, forall_and] at h
  obtain ⟨a, k⟩ := W.obeys _ h.1 h.2
  exact ⟨fun i => .mk0 _ (k.ne_zero i), k⟩

theorem rel_mul (x : ι → Point d) (h : ∀ i, Good (x i) p) (i j k) : W.rel (x i) (x j) p * W.rel (x j) (x k) p = W.rel (x i) (x k) p := by
  obtain ⟨a, h⟩ := W.exists_places x h
  rw [← p.pt_hom]; simp only [W.rel_eq h, mul_assoc, mul_inv_cancel_left]

theorem rel_scale (h : Good x p) (k : Good y p) (z : 0 < t) : W.rel x y (p.scale t) = W.rel x y p := by
  obtain ⟨a, h⟩ := W.exists_places ![x, y] (Fin.forall_fin_two.2 ⟨h, k⟩)
  have s := Rescale.scales p.Field z
  have k := h.map s.int z s.depth_int
  rw [show p.scale t = (s.int.comp p.hom).pt from Pt.ext (funext₂ fun _ _ => (Pt.lenTo_scale z).trans (by rw [← p.lenTo_hom]; exact (s.lenTo_map ..).symm))]
  refine (W.rel_eq (x := ![x, y]) (φ := s.int.comp p.hom) (a := fun i => .mk0 _ (k.ne_zero i)) k 0 1).trans (.trans ?_ (p.pt_hom ▸ W.rel_eq h 0 1).symm)
  have (i : Fin 2) : dir (.mk0 _ (k.ne_zero i)) = dir (a i) :=
    Subtype.ext (by simp [dir, norm_smul, smul_smul, abs_of_nonneg, Real.sqrt_ne_zero'.2 z])
  rw [this, this]

theorem rel_move (h : Good x p) (σ : D) : W.rel (S.move σ x) x p = W.Y.rot σ := by
  obtain ⟨a, h⟩ := W.exists_places (fun _ : Unit => x) fun _ => h
  have k := (h.comp fun _ : Fin 2 => ()).move ![σ, 1]
  have := W.rel_eq (x := fun i => S.move (![σ, 1] i) x) (φ := p.hom) (a := fun i => a () * (Units.mk0 _ (W.Y.u_ne_zero (![σ, 1] i)))⁻¹) k 0 1
  simpa [mul_assoc, show W.Y.rot 1 = 1 from (W.Y.hom W.rigid.bot).map_one,
    show ∀ σ, dir (.mk0 _ (W.Y.u_ne_zero σ)) = W.Y.rot σ from fun σ => Subtype.ext (by simp [dir, Shape.u, norm_smul])] using this

theorem rel_comap {x' y' : Point d'} (φ : R →ᵣ R') (h : ∀ a, φ (x a) = x' a) (k : ∀ a, φ (y a) = y' a) (p) : W.rel x y (Pt.comap φ p) = W.rel x' y' p :=
  congrArg (fun φ => W.relPt (p.comap φ)) (show φ.comp (ConfigurationRing.lift ![x, y]) = ConfigurationRing.lift ![x', y'] by
    ext i a
    · simpa using h (𝒪.ofConst A i)
    · fin_cases i <;> simp [h, k])

end Ref

variable [VComplete E] [VComplete E']

@[simps] def label [HasConst R] (τ : Act R (𝒪 E)) [τ.Unital] : Label E (Pt R) where
  toFun V := open Classical in if MeasurableSet V then τ.proj V else 0
  law := τ.measure
  mul a b := by simp [a, b, Act.proj_mul]
  compl m := by simp [m, eq_sub_iff_add_eq, Act.proj_add m.compl m disjoint_compl_left]
  rank m := by simp [m, Act.rank_proj]
  junk m := by simp [m]

namespace Ref
variable (W : Ref S) {l m : Label E S3}

inductive Joins (ρ ρ' : Act (𝒪 A) (𝒪 E)) : Label E S3 → Prop
  | mk {R : Type} [NRing R] [HasConst R] {d : Const A →ᵣ R} {x y : Point d} {τ : Act R (𝒪 E)} [τ.Unital] :
    (∀ᶠ a in Periods.far _, τ (x a) = ρ a) → (∀ᶠ a in Periods.far _, τ (y a) = ρ' a) → Joins ρ ρ' ((label τ).map (W.rel x y))

namespace Joins
variable {W} (h : W.Joins ρ ρ' l)
include h

theorem unique (k : W.Joins ρ ρ' m) : l = m := by
  obtain @⟨R, _, _, d, x, y, τ, _, a, b⟩ := h
  obtain @⟨R', _, _, d', x', y', τ', _, a', b'⟩ := k
  let V := Vars.tensor (𝒪.ofConst A)
  have key {R : Type} [NRing R] [HasConst R] {d : Const A →ᵣ R} (x y : Point d) (τ : Act R (𝒪 E)) [τ.Unital] {C} (m : MeasurableSet C) :
      (label τ).map (W.rel x y) W.measurable_rel C = (τ.comp (RTensor₂.lift (c := 𝒪.ofConst A) (d := 𝒪.ofConst A) x.hom y.hom (by simp)).toAct).proj
        (W.rel (V.old (.id A)) (V.var ()) ⁻¹' C) := by
    rw [Label.map_apply _ m, label_toFun, ite_eq_left (W.measurable_rel m), eq_comm, Act.proj_comap (τ := τ) (z := ()) (fun _ _ => rfl) (W.measurable_rel m)]
    congr 1; ext p
    exact iff_of_eq (congrArg (· ∈ C) (W.rel_comap _ (by simp [V]) (by simp [V]) p))
  ext C m
  rw [key _ _ _ m, key _ _ _ m]
  obtain ⟨z, e⟩ := agrees_iff.1 (Periods.agrees_pair (ρ := τ.comp (RTensor₂.lift (c := 𝒪.ofConst A) (d := 𝒪.ofConst A) x.hom y.hom (by simp)).toAct)
    (τ := τ'.comp (RTensor₂.lift x'.hom y'.hom (by simp)).toAct) ((a.and a').mono (by simp +contextual)) ((b.and b').mono (by simp +contextual)))
  exact Act.proj_comap (φ := NHom.id (RTensor₂ (𝒪.ofConst A) (𝒪.ofConst A))) e (W.measurable_rel m)

theorem smul (g : 𝔖) : W.Joins (g • ρ) (g • ρ') (g • l) := by
  obtain @⟨R, _, _, d, x, y, τ, _, a, b⟩ := h
  have : (g • τ).Unital := ⟨by simp [Act.smul_apply]⟩
  convert mk (W := W) (ρ := g • ρ) (ρ' := g • ρ') (τ := g • τ) (x := x) (y := y) (by simpa [Act.smul_apply] using far_smul g a)
    (by simpa [Act.smul_apply] using far_smul g b) using 1
  ext C m; simp [m, W.measurable_rel m, Act.smul_proj]

theorem map (k : IsLattice e ρ) (k' : IsLattice e ρ') (s : Scales t j) : W.Joins (s.int.toAct.comp ρ) (s.int.toAct.comp ρ') (l.image j) := by
  obtain @⟨R, _, _, d, x, y, τ, _, a, b⟩ := h
  convert mk (W := W) (ρ := s.int.toAct.comp ρ) (ρ' := s.int.toAct.comp ρ') (τ := s.int.toAct.comp τ) (a.mono fun _ => congrArg s.int)
    (b.mono fun _ => congrArg s.int) using 1
  have c := (W.measurable_rel (x := x) (y := y)).comp (Pt.continuous_scale s.pos).measurable
  rw [Label.map_congr (label τ) (m' := c) (((k.ae_good a).and (k'.ae_good b)).mono fun p h => (W.rel_scale h.1 h.2 s.pos).symm)]
  ext C m
  simp [m, c m, W.measurable_rel m, Act.proj_rescale s.pos s.coe_int s.rks_map]; rfl

end Joins

theorem exists_joins [Finite ι] {ρ : ι → Act (𝒪 A) (𝒪 E)} (h : ∀ i, IsLattice e (ρ i)) (p : Pairwise (ρ · ⫫ ρ ·)) :
    ∃ l : ι → ι → Label E S3, (∀ i j, W.Joins (ρ i) (ρ j) (l i j)) ∧ (∀ i j, (l i j)⁻¹ = l j i) ∧ ∀ i j k, Label.IsMul (l i j) (l j k) (l i k) := by
  obtain ⟨τ : Act (ConfigurationRing A ι) (𝒪 E), -, one, -, a⟩ := RTensor.exists_act (z := ()) (fun _ : ι => 𝒪.ofConst A) e.toAct ρ (fun i => agrees_iff.2 (h i).const)
    (fun _ _ n => (p n).commutes) apart_unit apart_unit
  have : τ.Unital := ⟨one.trans (map_one e)⟩
  replace a (i) : ∀ᶠ a in Periods.far _, τ (ConfigurationRing.var A i a) = ρ i a := agrees_iff.1 (a i)
  have mul := (ae_all_iff.2 fun i => (h i).ae_good (a i)).mono fun _ => W.rel_mul _
  refine ⟨_, fun i j => .mk (a i) (a j), fun i j => ?_, fun i j k => Label.isMul_iff.2 ⟨by simp, ?_⟩⟩
  · rw [Label.inv_map]; exact Label.map_congr _ (mul.mono fun _ e => inv_eq_of_mul_eq_one_right ((e i j i).trans (mul_eq_left.1 (e i i i))))
  · rw [Label.map_mul_map]; exact Label.map_congr _ (mul.mono fun _ e => e i j k)

end Ref
end QuaternionForms.Half
