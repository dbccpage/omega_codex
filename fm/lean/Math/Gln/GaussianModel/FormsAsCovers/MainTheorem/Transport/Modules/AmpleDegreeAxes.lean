import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Algebra
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Roof.Rows

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Filter Finset Grand
open Hall.Angles.Ordinary (cohomologyLength_Q_obj_eq pow_mem_of_noZero)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Rate.Roof (Rows toRows isIso_toRows)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {𝔸' : Axes 𝒜 r} {g h a b c : G}

theorem _root_.FormsAsCovers.Summit.Model.IsExactAt.onto {M : GrMod 𝒜 (ModuleCat.{0} R)} (e : Summit.Model.IsExactAt 𝔸 M a) (u : a + r • 𝔸.h = b)
    (v : a + (r + 1) • 𝔸.h = c) (N : AddSubgroup (M.obj c)) (l : ∀ i w, M.act b c (𝔸.x i) w ∈ N) (x) : x ∈ N := by
  obtain rfl : a + #(univ : Finset (Fin (r + 1))) • 𝔸.h = c := by simpa using v
  obtain ⟨w, k⟩ := (e (Pi.single univ x)).1 <| funext fun U => (Summit.Model.koszul_apply ..).trans <| sum_eq_zero fun i _ => by
    rw [Pi.single_eq_of_ne (show U.erase i ≠ univ from fun e => notMem_erase i U (e ▸ mem_univ i)), map_zero, smul_zero]
  rw [← (congrFun k univ).trans (Pi.single_eq_same ..), Summit.Model.koszul_apply]
  refine sum_mem fun i _ => zsmul_mem ?_ _
  obtain rfl : a + #(univ.erase i) • 𝔸.h = b := by simpa using u
  exact l ..

theorem _root_.FormsAsCovers.Summit.Model.IsExactAt.injective {M : GrMod 𝒜 (ModuleCat.{0} R)} (e : Summit.Model.IsExactAt 𝔸 M a) (u : a = b) (v : a + 𝔸.h = c)
    {x : M.obj b} (z : ∀ i, M.act b c (𝔸.x i) x = 0) : x = 0 := by
  obtain rfl : a + #(∅ : Finset (Fin (r + 1))) • 𝔸.h = b := by simpa using u
  obtain ⟨w, k⟩ := (e (Pi.single ∅ x)).1 <| funext fun U => (Summit.Model.koszul_apply ..).trans <| sum_eq_zero fun i m => by
    have n := card_erase_add_one m
    generalize U.erase i = T at n
    obtain rfl | ne := eq_or_ne T ∅
    · obtain rfl : a + #U • 𝔸.h = c := by simpa [← n] using v
      rw [Pi.single_eq_same, z, smul_zero]
    · rw [Pi.single_eq_of_ne ne, map_zero, smul_zero]
  exact ((congrFun k ∅).trans (Pi.single_eq_same ..)).symm.trans (Summit.Model.koszul_apply ..)

variable (𝔸 𝔸') in
class Same : Prop where
  left : 𝔸.NoZero (.range 𝔸'.x)
  right : 𝔸'.NoZero (.range 𝔸.x)

theorem Same.symm (s : Same 𝔸 𝔸') : Same 𝔸' 𝔸 := ⟨s.2, s.1⟩

section
variable [BigLength R] [s : Same 𝔸 𝔸']

instance (priority := low) Same.derives : Derives 𝔸 𝔸' (𝟭 (GrMod 𝒜 (ModuleCat.{0} R))) :=
  (derives_iff ..).2 fun K z => Large.isZero_iff.2 fun a j => (cohomologyLength_Q_obj_eq s.1 s.2 K a j).trans (Large.isZero_iff.1 z a j)

variable (𝔸 𝔸' R) in
def Same.large : 𝔸.Large R ⥤ 𝔸'.Large R := derive 𝔸 𝔸' (𝟭 _)

instance : (Same.large 𝔸 R 𝔸').CommShift ℤ := inferInstanceAs ((derive ..).CommShift ℤ)
instance : (Same.large 𝔸 R 𝔸').IsTriangulated := inferInstanceAs (derive ..).IsTriangulated

variable (𝔸') in
def Same.model : Axes.Model (Same.large 𝔸 R 𝔸') (𝟭 _) :=
  ⟨deriveQ 𝔸 𝔸' (𝟭 _) ≪≫ Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso ..) _⟩

@[simp] theorem Same.homologyLength_large_obj (E : 𝔸.Large R) (a j) : ((Same.large 𝔸 R 𝔸').obj E).hl a j = E.hl a j :=
  (cohomologyLength_congr₂ ((Same.model 𝔸').on E.complexIso) a j).trans ((cohomologyLength_Q_obj_eq s.1 s.2 E.cx a j).trans (cohomologyLength_congr₂ E.complexIso a j).symm)

omit [BigLength R] in
theorem Same.torsion : 𝔸'.torsion R = 𝔸.torsion R :=
  have k {𝔸 𝔸' : Axes 𝒜 r} (s : Same 𝔸 𝔸') : 𝔸.torsion R ≤ 𝔸'.torsion R := fun _ t i =>
    nilp_of_mem (Set.forall_mem_range.2 𝔸.central) (Set.forall_mem_range.2 t) (s.2 i).choose_spec
  (k s.symm).antisymm (k s)

@[simp] theorem Same.hrank_large {E F : 𝔸.Large R} (f : E ⟶ F) (a j) : hrank ((Same.large 𝔸 R 𝔸').map f) a j = hrank f a j := by
  refine rk_ext (Same.large 𝔸 R 𝔸') (𝔸'.rankFn R a j) (fun {K L} f => ?_) f
  have k {𝔹 : Axes 𝒜 r} (e : 𝔹.torsion R = 𝔸.torsion R) : hrank ((𝔹.Q R).map f) a j = erank ((PartCohomology 𝒜 R a j).map ((𝔸.cech R).map f)) := by
    have iso K : IsIso ((𝔹.Q R).map ((𝔸.toCech R).app K)) := (isIso_Q_iff _).2 fun j =>
      (𝔸.isoMod_toCech K j).imp (fun t => negligible_of_torsion (e.ge _ t)) fun t => negligible_of_torsion (e.ge _ t)
    have sat K : 𝔹.Saturated ((𝔸.cech R).obj K) a := 𝔹.saturated_of_loc (by unfold loc; rw [e]; exact 𝔸.loc_cech K) a
    exact (hrank_congr (asIso ((𝔹.Q R).map ((𝔸.toCech R).app _))) (asIso ((𝔹.Q R).map ((𝔸.toCech R).app _)))
      ((Functor.whiskerRight (𝔸.toCech R) (𝔹.Q R)).naturality f) a j).trans (hrank_Q _ (sat _) (sat _) j)
  exact (hrank_congr ((Same.model 𝔸').iso.app K) ((Same.model 𝔸').iso.app L) ((Same.model 𝔸').iso.hom.naturality f) a j).trans
    (((k Same.torsion).trans (k rfl).symm).trans (hrank_largeLocalisation_map ..))

instance : KeepsFin (Same.large 𝔸 R 𝔸') := ⟨fun {E} f => GradedComplexes.isFin_of_homologyLength_lt_top fun _ _ => funext (Same.homologyLength_large_obj (𝔸' := 𝔸') E _) ▸ esum_cohomologyLength_lt_top f _⟩

def Same.back [Same 𝔸' 𝔸] : Same.large 𝔸 R 𝔸' ⋙ Same.large 𝔸' R 𝔸 ≅ 𝟭 _ := ((Same.model 𝔸').comp (Same.model 𝔸)).liftIso .id (.refl _)

instance : (Same.large 𝔸 R 𝔸').IsEquivalence := have := s.symm; .mk' _ Same.back.symm Same.back

variable (𝔸') in
abbrev switch : 𝔸.Mod R ⥤ 𝔸'.Mod R := FinPart.map (Same.large 𝔸 R 𝔸')

instance : (switch (𝔸 := 𝔸) (R := R) 𝔸').IsEquivalence :=
  have := s.symm; { essSurj := ⟨fun X => ⟨(switch 𝔸).obj X, ⟨ObjectProperty.isoMk _ (Same.back.app X.obj)⟩⟩⟩ }

def switchTw (g : G) (X : 𝔸.Mod R) : (tw 𝔸' R g).obj ((switch 𝔸').obj X) ≅ (switch 𝔸').obj ((tw 𝔸 R g).obj X) :=
  ObjectProperty.isoMk _ ((Axes.Model.twist g).on ((Same.model 𝔸').on X.obj.complexIso) ≪≫ ((Same.model 𝔸').on ((Axes.Model.twist g).on X.obj.complexIso)).symm)

omit s in
def rowsIso {K : GradedComplex 𝒜 R} (h : ∀ a, 𝔸.Saturated K a) (j) : (K.homology j).map (GenericFibreTheory.Rational.toQuot R) ≅ (Rows 𝔸 R j).obj ((𝔸.Q R).obj K) :=
  @asIso _ _ _ _ ((toRows 𝔸 R j).app K) ((GrMod.isIso_iff _).2 fun a => isIso_toRows (h a) j)

variable (𝔸') in
theorem Same.exists_model (X : 𝔸.Large R) : ∃ (L : _) (_ : X ≅ (𝔸.Q R).obj L), (∀ a, 𝔸.Saturated L a) ∧ ∀ a, 𝔸'.Saturated L a := by
  let f : AxesMap 𝔸' 𝔸 := ⟨.id G, .id B, fun _ _ => id, 𝔸'.central, s.1⟩
  obtain ⟨L, u, i, a, b⟩ := f.exists_local X.cx
  have : IsIso ((𝔸.Q R).map u) := (isIso_Q_iff _).2 fun j => (i j).imp negligible_of_torsion negligible_of_torsion
  have e : f.res R ≅ 𝟭 _ := NatIso.ofComponents (fun M => Hom.isoMk' (fun a => .refl (M.obj a)) fun a b _ m => M.restrict_act _ _ f.mem m) fun _ => rfl
  exact ⟨L, X.complexIso ≪≫ asIso ((𝔸.Q R).map u), a, fun g => (b g).of_iso ((NatIso.mapHomologicalComplex e _).app L)⟩

variable (𝔸') in
theorem coh_switch (j) (X : 𝔸.Mod R) : Nonempty (coh j ((switch 𝔸').obj X) ≅ coh j X) := by
  obtain ⟨L, i, a, b⟩ := Same.exists_model 𝔸' X.obj
  have e := (Rows 𝔸' R j).mapIso ((Same.model 𝔸').on i) ≪≫ (rowsIso b j).symm ≪≫ rowsIso a j ≪≫ (Rows 𝔸 R j).mapIso i.symm
  exact ⟨GrMod.isoMk (fun a => ObjectProperty.isoMk _ ((GrMod.eval 𝒜 _ a).mapIso e)) fun _ _ _ => ObjectProperty.hom_ext _ (e.hom.comm ..)⟩

@[simp] theorem size_switch (X : 𝔸.Mod R) : size h ((switch 𝔸').obj X) = size h X :=
  sum_congr rfl fun _ _ => tsum_congr fun j => len_congr ((GrMod.eval 𝒜 _ _).mapIso (coh_switch 𝔸' j X).some)

@[simp] theorem loss_switch (x) (X : 𝔸.Mod R) : loss h g x ((switch 𝔸').obj X) = loss h g x X := sum_congr rfl fun _ _ => tsum_congr fun j => by
  obtain ⟨e⟩ := coh_switch 𝔸' j X
  have := (GrMod.isIso_iff e.hom).1 inferInstance
  rw [isoError_eq, isoError_eq, ← rank_comp_mono _ (e.hom.app _), e.hom.comm, rank_epi_comp, len_congr (asIso (e.hom.app _)), len_congr (asIso (e.hom.app _))]

@[simp] theorem thin_switch (U) (X : 𝔸.Mod R) : thin U h g ((switch 𝔸').obj X) = thin U h g X := iSup_congr fun _ => loss_switch ..

end

variable [Module ℝ G] {A : Rich 𝔸} {x y : ℝ}

namespace Dom

theorem neg (d : Dom A h g) : Dom A h (-g) := ⟨sub_eq_add_neg h g ▸ d.2, (sub_neg_eq_add h g).symm ▸ d.1⟩

theorem add (d : Dom A h g) (e : Dom A a b) : Dom A (h + a) (g + b) := ⟨by convert add_mem d.1 e.1 using 1; abel, by convert add_mem d.2 e.2 using 1; abel⟩

theorem sub (d : Dom A h g) (e : Dom A a b) : Dom A (h + a) (g - b) := sub_eq_add_neg g b ▸ d.add e.neg

theorem smul (d : Dom A h g) (p : 0 ≤ x) : Dom A (x • h) (x • g) := ⟨smul_add x h g ▸ A.nef.smul_mem p d.1, smul_sub x h g ▸ A.nef.smul_mem p d.2⟩

theorem congr (d : Dom A h g) (e : h = a := by module) (e' : g = b := by module) : Dom A a b := e ▸ e' ▸ d

theorem of_nef (u : g ∈ A.nef) (v : h - g ∈ A.nef) : Dom A h g := ⟨by convert add_mem v (add_mem u u) using 1; abel, v⟩

theorem refl (u : h ∈ A.nef) : Dom A h h := of_nef u (by simp)

theorem zero (u : h ∈ A.nef) : Dom A h 0 := of_nef (zero_mem _) (by simpa)

theorem nef (d : Dom A h g) : h ∈ A.nef := by convert A.nef.smul_mem (r := (2⁻¹ : ℝ)) (by simp) (add_mem d.1 d.2) using 1; module

theorem mono (d : Dom A h g) (l : a - h ∈ A.nef) : Dom A a g := (d.add (zero l)).congr

theorem trans (d : Dom A a h) (e : Dom A h g) : Dom A a g := e.mono d.2

theorem of_le (u : h ∈ A.nef) (d : Dom A (x • h) g) (l : x ≤ y) : Dom A (y • h) g := d.mono (sub_smul y x h ▸ A.nef.smul_mem (sub_nonneg.2 l) u)

theorem of_abs (u : h ∈ A.nef) (l : |x| ≤ y) : Dom A (y • h) (x • h) :=
  ⟨add_smul y x h ▸ A.nef.smul_mem (by grind) u, sub_smul y x h ▸ A.nef.smul_mem (by grind) u⟩

end Dom

namespace IsAmple

theorem polar : IsAmple A 𝔸.h := ⟨1, one_pos, by simp⟩

theorem nef : IsAmple A h → h ∈ A.nef | ⟨_, p, m⟩ => by simpa using add_mem m (A.nef.smul_mem p.le A.mem)

theorem add : IsAmple A h → g ∈ A.nef → IsAmple A (h + g) | ⟨c, p, m⟩, n => ⟨c, p, by convert add_mem m n using 1; abel⟩

theorem smul : IsAmple A h → 0 < x → IsAmple A (x • h) | ⟨c, p, m⟩, q => ⟨x * c, mul_pos q p, by convert A.nef.smul_mem q.le m using 1; module⟩

theorem eventually (k : IsAmple A h) (g : G) : ∀ᶠ x : ℝ in atTop, Dom A (x • h) g := by
  have this g : ∀ᶠ x : ℝ in atTop, x • h - g ∈ A.nef := by
    obtain ⟨⟨c, p, m⟩, y, n⟩ := And.intro k (A.absorbs g)
    filter_upwards [eventually_ge_atTop 0, (tendsto_id.atTop_mul_const p).eventually_ge_atTop y] with x z l
    convert add_mem (A.nef.smul_mem z m) (A.mono n l) using 1; simp only [id]; module
  exact ((this (-g)).and (this g)).mono fun _ h => by simpa [Dom] using h

end IsAmple

theorem mem_span [s : Same 𝔸 𝔸'] (n : 𝔸'.h ∈ A.nef) (l : a - (r + 1) • 𝔸'.h ∈ A.nef) {z} (m : z ∈ 𝒜 a) : z ∈ Ideal.span (.range 𝔸'.x) :=
  (Summit.Model.good_iff_exact.1 (fun k => good_of_noZero s.1 s.2 (A.good (add_mem l (nsmul_mem n k)))) 0).onto (b := a - 𝔸'.h) (c := a) (by module) (by module)
    ((Ideal.span (.range 𝔸'.x)).toAddSubgroup.comap (AddSubgroupClass.subtype (𝒜 a))) (fun i w => Set.mem_of_eq_of_mem (s := Ideal.span (.range 𝔸'.x))
      ((selfMod_act (by simpa using 𝔸'.mem i) w).trans (𝔸'.central ..)) (Ideal.mul_mem_left _ _ (Ideal.mem_span_range_self (f := 𝔸'.x) (x := i)))) ⟨z, m⟩

theorem IsAmple.pow_mem [Same 𝔸 𝔸'] (k : IsAmple A h) (n : 𝔸'.h ∈ A.nef) {z} (m : z ∈ 𝒜 h) : ∃ n : ℕ, z ^ n ∈ Ideal.span (.range 𝔸'.x) :=
  (tendsto_natCast_atTop_atTop.eventually (k.eventually ((r + 1) • 𝔸'.h))).exists.imp fun i d =>
    mem_span n d.2 (Nat.cast_smul_eq_nsmul ℝ i h ▸ SetLike.pow_mem_graded i m)

theorem Same.refl : Same 𝔸 𝔸 := have h : 𝔸.NoZero (.range 𝔸.x) := fun i => ⟨1, Ideal.subset_span ⟨i, (pow_one _).symm⟩⟩; ⟨h, h⟩

theorem IsAmple.same (k : IsAmple A 𝔸'.h) (no : 𝔸.NoZero (.range 𝔸'.x)) : Same 𝔸 𝔸' := have := Same.refl (𝔸 := 𝔸); ⟨no, fun i => k.pow_mem A.mem (𝔸'.mem i)⟩

@[simps] def IsAmple.axesOf (k : IsAmple A h) (z : Fin (r + 1) → B) (mem : ∀ i, z i ∈ 𝒜 h) (central : ∀ i y, Commute (z i) y) : Axes 𝒜 r :=
  ⟨h, z, mem, central, fun g i => by
    obtain ⟨m, l, -⟩ := (tendsto_natCast_atTop_atTop.eventually (k.eventually g)).exists
    obtain ⟨t, d, no⟩ := A.sections l
    have := Same.refl (𝔸 := 𝔸)
    refine (pow_mem_of_noZero (central i) (k.pow_mem A.mem (mem i)) no).imp fun _ e => Ideal.span_mono (Set.range_subset_iff.2 fun j => Set.mem_iUnion.2 ⟨(m : ℤ), ?_⟩) e
    rw [show g + (m : ℤ) • h = (t j).g by rw [d]; module]; exact (t j).mem⟩

@[simps! h] def IsAmple.axes (k : IsAmple A h) : Axes 𝒜 r :=
  k.axesOf (fun i => ((A.sections k.nef).choose i).x) (fun i => ((A.sections k.nef).choose_spec.1 i).subst (motive := (_ ∈ 𝒜 ·)) (Form.mem _)) fun _ => Form.central _

instance (k : IsAmple A h) : Same 𝔸 k.axes := IsAmple.same (𝔸' := k.axes) k (A.sections k.nef).choose_spec.2

@[simps! nef] def IsAmple.richOfAmple [s : Same 𝔸 𝔸'] (k : IsAmple A 𝔸'.h) : Rich 𝔸' where
  nef := A.nef
  mem := k.nef
  absorbs g := (k.eventually g).exists.imp fun _ => And.right
  sections m := (A.sections m).imp fun _ h => ⟨h.1, fun i => pow_mem_of_noZero (𝔸'.central i) (s.2 i) h.2⟩
  good m := good_of_noZero s.1 s.2 (A.good m)
  spans m := (A.sections m).imp fun t ⟨d, no⟩ => ⟨d, by
    choose n e using no
    have p := (IsAmple.polar (A := A)).add (nsmul_mem A.mem (univ.sup n))
    let V := p.axesOf (𝔸.x · ^ (univ.sup n + 1)) (fun i => (𝔸.form i).pow_mem _ (succ_nsmul' ..)) fun i y => (𝔸.central i y).pow_left _
    have := IsAmple.same (𝔸' := V) p fun i => ⟨_, Ideal.subset_span ⟨i, rfl⟩⟩
    exact (k.eventually ((r + 1) • V.h)).mono fun _ l _ m => Ideal.span_le.2 (Set.range_subset_iff.2 fun i =>
      Ideal.pow_mem_of_pow_mem _ (e i) ((le_sup (mem_univ i)).trans (Nat.le_succ _))) (mem_span (𝔸' := V) p.nef l.2 m)⟩
  irrelevant _ p _ := (k.smul p).pow_mem k.nef

abbrev IsAmple.rich (k : IsAmple A h) : Rich k.axes := IsAmple.richOfAmple (𝔸' := k.axes) k

end FormsAsCovers.Summit.Transport
