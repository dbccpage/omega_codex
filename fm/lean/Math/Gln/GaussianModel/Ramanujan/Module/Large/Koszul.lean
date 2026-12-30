import Gln.GaussianModel.Ramanujan.Module.Large.Twist

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Pairing Large
open scoped ENNReal

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {E F K : 𝔸.Large R} {x y : Subring.center B} {a b c g : G}

abbrev Form.of (x : Subring.center B) (h : x.1 ∈ 𝒜 g) : Form 𝒜 := ⟨g, x, h, fun z => (Subring.mem_center_iff.1 x.2 z).symm⟩

namespace Large

abbrev times (E : 𝔸.Large R) (x : Subring.center B) (g : G) : E ⟶ (𝔸.twist R g).obj E := (𝔸.toTwist R x g).app E

@[reassoc] theorem comp_times (f : E ⟶ F) : f ≫ F.times x g = E.times x g ≫ (𝔸.twist R g).map f := (𝔸.toTwist R x g).naturality f

theorem times_shift (n : ℤ) : times (E⟦n⟧) x g = (E.times x g)⟦n⟧' ≫ ((𝔸.twist R g).commShiftIso n).inv.app E := by
  simpa using NatTrans.app_shift (𝔸.toTwist R x g) n E

variable (ρ : RankFn (𝔸.Large R))

theorem rk_times_shift (n : ℤ) : ρ.rk (times (E⟦n⟧) x g) = ρ.rk ((E.times x g)⟦n⟧') := by rw [times_shift]; exact ρ.comp_iso ..

theorem rk_times_twist : ρ.rk (((𝔸.twist R a).obj E).times x g) = ρ.rk ((𝔸.twist R a).map (E.times x g)) := by
  simpa using congrArg ρ.rk ((𝔸.toTwist_twist R x E (add_comm a g)).trans (𝔸.twist_map_toTwist R x E rfl).symm)

theorem rk_times_sq (y : Form 𝒜) (n : ℕ) {f : E ⟶ F} {p : F ⟶ K} (t : IsTri f p) : ρ.rk (F.times (y.cen ^ (n + n)) ((n + n) • y.g)) ≤
    ρ.rk (p ≫ K.times (y.cen ^ n) (n • y.g)) + ρ.rk ((𝔸.twist R (n • y.g)).map (f ≫ F.times (y.cen ^ n) (n • y.g))) := by
  rw [times, pow_add, ← toTwist_comp _ _ _ _ _ (y.pow_mem n rfl), ← twist_map_toTwist _ _ _ _ (add_smul n n y.g).symm, ← Category.assoc, ρ.comp_iso,
    comp_times p, Functor.map_comp]
  exact ρ.ghost (t.map (𝔸.twist R _)) ..

theorem hrank_times {K : GradedComplex 𝒜 R} (h : ∀ a, 𝔸.Saturated K a) (i : E ≅ (𝔸.Q R).obj K) (x g a j) :
    hrank (E.times x g) a j = erank ((K.homology j).act a (a + g) x) := by
  have := NatTrans.app_homology (F := GrMod.eval 𝒜 _ a) (G := GrMod.eval 𝒜 _ (a + g)) ⟨fun M => M.act _ _ x.1, fun _ _ f => (f.comm ..).symm⟩ (K.sc j)
  exact (hrank_congr _ _ (Strict.toTwist i) a j).trans ((hrank_Q _ (h a) (saturated_twist.2 (h _)) j).trans
    ((congrArg erank this).trans ((imageLength_epi_comp ..).trans (imageLength_comp_mono ..))).symm)

theorem exists_saturated (E : 𝔸.Large R) : ∃ K, (∀ a, 𝔸.Saturated K a) ∧ Nonempty (E ≅ (𝔸.Q R).obj K) :=
  ⟨_, 𝔸.saturated_cech E.cx, ⟨E.complexIso ≪≫ asIso ((𝔸.Q R).map ((𝔸.toCech R).app E.cx))⟩⟩

theorem exists_module (E : 𝔸.Large R) (j : ℤ) : ∃ M : GrMod 𝒜 (ModuleCat.{0} R), (∀ a, E.hl a j = elen (M.obj a)) ∧
    ∀ x g a, hrank (E.times x g) a j = erank (M.act a (a + g) x) :=
  have ⟨K, h, ⟨i⟩⟩ := E.exists_saturated
  ⟨K.homology j, fun a => (cohomologyLength_congr₂ i a j).trans ((cohomologyLength_of_saturated₂ (h a) j).trans (objectLength_congr ((Serre.homologyIso (GrMod.eval 𝒜 _ a) j).app K))), (hrank_times h i · · · j)⟩

open Classical in
@[simps] def nonzero : RankFn (𝔸.Large R) where
  rk f := if f = 0 then 0 else ∞
  zero := by simp
  mono := by rintro _ _ _ _ _ g ⟨u, v, rfl⟩; by_cases g = 0 <;> simp [*]
  ghost {_ _ _ _ _ f g} t u v := by
    by_cases a : u ≫ g = 0
    · obtain ⟨w, rfl⟩ := t.lift u a
      by_cases b : f ≫ v = 0 <;> simp [b]
    · simp [a]

def Nil (y : Form 𝒜) (E : 𝔸.Large R) : Prop := ∃ n : ℕ, E.times (y.cen ^ n) (n • y.g) = 0

namespace Nil
variable {y : Form 𝒜}

theorem twist (h : Nil y E) : Nil y ((𝔸.twist R a).obj E) := h.imp fun n e => by
  simpa [e, -SubmonoidClass.mk_pow] using rk_times_twist nonzero (E := E) (a := a) (x := y.cen ^ n) (g := n • y.g)

theorem shift (h : Nil y E) {k : ℤ} : Nil y (E⟦k⟧) := h.imp fun n e => by rw [times_shift, e, Functor.map_zero]; exact zero_comp

theorem of_tri {f : E ⟶ F} {p : F ⟶ K} (t : IsTri f p) (n : ℕ) (h : f ≫ F.times (y.cen ^ n) (n • y.g) = 0) (h' : p ≫ K.times (y.cen ^ n) (n • y.g) = 0) :
    Nil y F := ⟨n + n, by simpa [h, h', -SubmonoidClass.mk_pow] using rk_times_sq nonzero y n t⟩

theorem ext (t : IsExt E F K) : Nil y E → Nil y K → Nil y F := fun ⟨m, h⟩ ⟨n, h'⟩ =>
  have ⟨_, _, t⟩ := t
  have k {E : 𝔸.Large R} {m} n (h : E.times (y.cen ^ m) (m • y.g) = 0) : E.times (y.cen ^ (m + n)) ((m + n) • y.g) = 0 := by
    rw [times, pow_add, ← toTwist_comp _ _ _ _ _ (y.pow_mem m rfl)]; exact (h =≫ _).trans zero_comp
  of_tri t (m + n) (by rw [comp_times, k n h, zero_comp]) (by rw [add_comm, k m h', comp_zero])

theorem cone {n : ℕ} {p : _ ⟶ K} (t : IsTri (E.times x g) p) (e : y.cen ^ n = x) (e' : n • y.g = g) : Nil y K := by
  obtain ⟨w, d⟩ := id t
  refine of_tri (f := p) (p := w) (isTri_of_mem (Pretriangulated.rot_of_distTriang _ d)) n ?_ ?_ <;> rw [e, e']
  · rw [comp_times, times, (cancel_mono _).1 ((𝔸.toTwist_twist R x E (rfl : g + g = _)).trans (𝔸.twist_map_toTwist R x E rfl).symm)]
    exact (t.map (𝔸.twist R g)).zero
  · rw [times_shift]; exact (Pretriangulated.comp_distTriang_mor_zero₃₁_assoc _ d _).trans zero_comp

end Nil

theorem isZero_of_nil {s : Set B} (h : 𝔸.NoZero s) (n : ∀ z ∈ s, ∃ y : Form 𝒜, y.x = z ∧ Nil y E) : IsZero E := by
  obtain ⟨K, sat, ⟨e⟩⟩ := E.exists_saturated
  refine (isZero_Q_iff.2 fun j i => Faint.of_mem (S := s) (fun z m => ?_) (fun z m => ?_) (h i).choose_spec).of_iso e <;> obtain ⟨y, rfl, k, w⟩ := n z m
  exacts [y.central, y.faint_of_imageLength fun a => ⟨k, add_comm a _ ▸ (hrank_times sat e (y.cen ^ k) (k • y.g) a j).symm.trans (by rw [w, hrank_zero])⟩]

end Large

variable (𝔸 E)

theorem exists_koszul (n : ℕ) : ∃ K : ℕ → 𝔸.Large R, K 0 = E ∧ (∀ i, IsExt (K i) ((𝔸.twist R (n • 𝔸.h)).obj (K i)) (K (i + 1))) ∧ IsZero (K (r + 1)) := by
  choose C p t using fun (i : ℕ) (E : 𝔸.Large R) => IsTri.cone (E.times (𝔸.cen (.ofNat _ i) ^ n) (n • 𝔸.h))
  have h k : ∀ i < k, Nil (𝔸.form (.ofNat _ i)) (Nat.rec E C k) := by
    induction k with
    | zero => simp
    | succ k ih => exact Nat.forall_lt_succ_right.2 ⟨fun i l => .ext (t ..).isExt.rot (ih i l).twist (ih i l).shift, .cone (t ..) rfl rfl⟩
  exact ⟨Nat.rec E C, rfl, fun _ => (t ..).isExt, isZero_of_nil (s := .range 𝔸.x) (fun i => ⟨1, Ideal.subset_span (by simp)⟩)
    (Set.forall_mem_range.2 fun i => ⟨𝔸.form i, rfl, by simpa using h _ i i.2⟩)⟩

theorem isIso_toTwist_cone (hx : x.1 ∈ 𝒜 a) (hy : y.1 ∈ 𝒜 b) (h : 𝔸.NoZero {x.1, y.1}) {C : 𝔸.Large R} {p : _ ⟶ C}
    (t : IsTri ((𝔸.toTwist R x a).app E) p) : IsIso ((𝔸.toTwist R y b).app C) := by
  obtain ⟨Z, q, t'⟩ := IsTri.cone (C.times y b)
  have n : Nil (.of x hx) C := .cone t (pow_one _) (one_smul ..)
  refine t'.isIso_left.2 (isZero_of_nil h ?_)
  rintro _ (rfl | rfl)
  exacts [⟨.of x hx, rfl, .ext t'.isExt.rot n.twist n.shift⟩, ⟨.of y hy, rfl, .cone t' (pow_one _) (one_smul ..)⟩]

omit [BigLength R] in
theorem isoModSerre_twistMultiplication (hx : x.1 ∈ 𝒜 g) (e : a + g = b) (M) : (nilp R x.1).isoModSerre ((twistMultiplication 𝒜 _ x a b).app M) := by
  refine ⟨nilp_kernel _ fun t z => ⟨1, tot_ext fun d => ?_⟩, nilp_cokernel _ fun t => ⟨1, ?_⟩⟩ <;> rw [pow_one]
  · have k c (h : c = d - g + b) : M.act _ c x (totPart (M.twist a) (d - g) t) = 0 := by
      subst h; exact (totPart_map ((twistMultiplication 𝒜 _ x a b).app M) t).symm.trans (by rw [z, map_zero])
    rw [totPart_smul hx (add_sub_cancel g d), map_zero]; exact k _ (by grind)
  · induction t using Tot.induction with
    | add _ _ h h' => obtain ⟨⟨m, h⟩, n, h'⟩ := And.intro h h'; exact ⟨m + n, by rw [smul_add, map_add, h, h']⟩
    | of d m =>
      refine ⟨Tot.of (M.twist a) (g + d) (M.act _ _ 1 m), ?_⟩
      rw [Tot.smul_of _ hx rfl]
      exact ((Tot.map_of ((twistMultiplication 𝒜 _ x a b).app M) (a := g + d) _).trans
        (congrArg (fun f : M.obj _ ⟶ _ => Tot.of (M.twist b) (g + d) (f m)) (one_comp_act M (show d + b = g + d + a by grind) x.1))).symm

theorem shortExact_pair {C A : Type*} [Category C] [Preadditive C] [Category A] [Abelian A] (T : C ⥤ A) [T.Additive] {X Y Z : C} [HasBinaryBiproduct Y Y] {u v : X ⟶ Y}
    {u' v' : Y ⟶ Z} (w : biprod.lift u v ≫ biprod.desc v' (-u') = 0) (h : IsIso (T.map u) ∧ IsIso (T.map u') ∨ IsIso (T.map v) ∧ IsIso (T.map v')) :
    ((ShortComplex.mk _ _ w).map T).ShortExact := by
  have c : T.map u ≫ T.map v' = T.map v ≫ T.map u' := by simpa [add_neg_eq_zero] using congrArg T.map w
  have t := (T.map_id _).symm.trans (congrArg T.map (biprod.total (X := Y) (Y := Y)).symm)
  obtain ⟨_, _⟩ | ⟨_, _⟩ := h
  · refine ShortComplex.Splitting.shortExact (S := .mk (T.map _) (T.map _) _)
      ⟨T.map biprod.fst ≫ inv (T.map u), -inv (T.map u') ≫ T.map biprod.inr, by simp [← T.map_comp_assoc], by simp [← T.map_comp], .trans ?_ t.symm⟩
    simp [biprod.lift_eq, biprod.desc_eq, (IsIso.eq_inv_comp _).2 c, -biprod.total]
    abel
  · refine ShortComplex.Splitting.shortExact (S := .mk (T.map _) (T.map _) _)
      ⟨T.map biprod.snd ≫ inv (T.map v), inv (T.map v') ≫ T.map biprod.inl, by simp [← T.map_comp_assoc], by simp [← T.map_comp], .trans ?_ t.symm⟩
    simp [biprod.lift_eq, biprod.desc_eq, (IsIso.eq_inv_comp _).2 c.symm, -biprod.total]
    abel

theorem shortExact_pair' {C A : Type*} [Category C] [Preadditive C] [Category A] [Abelian A] (T : C ⥤ A) [T.Additive] (P : ObjectProperty A) [P.IsSerreClass]
    {X Y Z : C} [HasBinaryBiproduct Y Y] {u v : X ⟶ Y} {u' v' : Y ⟶ Z} (w : biprod.lift u v ≫ biprod.desc v' (-u') = 0)
    (h : P.isoModSerre (T.map u) ∧ P.isoModSerre (T.map u') ∨ P.isoModSerre (T.map v) ∧ P.isoModSerre (T.map v')) :
    (((ShortComplex.mk _ _ w).map T).map (Serre.q P)).ShortExact := shortExact_pair (T ⋙ Serre.q P) w (by simp only [← Serre.isIso_q] at h; exact h)

theorem isTri_square (h : 𝔸.NoZero {x.1, y.1}) {X Y Z : GradedComplex 𝒜 R} {u v : X ⟶ Y} {u' v' : Y ⟶ Z} (w : u ≫ v' = v ≫ u')
    (i : ∀ n, (nilp R x.1).isoModSerre (u.f n) ∧ (nilp R x.1).isoModSerre (u'.f n))
    (j : ∀ n, (nilp R y.1).isoModSerre (v.f n) ∧ (nilp R y.1).isoModSerre (v'.f n)) :
    IsTri (biprod.lift ((𝔸.Q R).map u) ((𝔸.Q R).map v)) (biprod.desc ((𝔸.Q R).map v') ((𝔸.Q R).map (-u'))) := by
  replace w : biprod.lift u v ≫ biprod.desc v' (-u') = 0 := by simp [w]
  have := preservesBinaryBiproducts_of_preservesBiproducts (𝔸.Q R)
  refine IsTri.of_iso (f := (𝔸.Q R).map (biprod.lift u v)) (g := (𝔸.Q R).map (biprod.desc v' (-u'))) (𝔸.isTri_Q_of_short (S := .mk _ _ w) fun n => ?_)
    (.refl _) ((𝔸.Q R).mapBiprod ..) (.refl _) ((biprod.map_lift_mapBiprod ..).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (biprod.mapBiprod_hom_desc ..).symm)
  have s : ∀ z ∈ ({x.1, y.1} : Set B), (((ShortComplex.mk _ _ w).map (HomologicalComplex.eval _ _ n)).map (Serre.q (nilp R z))).ShortExact := by
    intro z m
    have := shortExact_pair' (HomologicalComplex.eval (GrMod 𝒜 (ModuleCat.{0} R)) (.up ℤ) n) (nilp R z) (u := u) (v := v) (u' := u') (v' := v') w
    obtain rfl | rfl := m
    exacts [this (.inl (i n)), this (.inr (j n))]
  generalize (ShortComplex.mk _ _ w).map (HomologicalComplex.eval _ _ n) = S at s
  have z {M} (k : ∀ z ∈ ({x.1, y.1} : Set B), nilp R z M) : 𝔸.negligible R M := negligible_of_torsion fun i =>
    nilp_of_mem (by rintro _ (rfl | rfl) b <;> exact (Subring.mem_center_iff.1 (Subtype.prop _) b).symm) k (h i).choose_spec
  open ObjectProperty.SerreClassLocalization in
  exact ⟨z fun z m => (mono_map_iff (Serre.q (nilp R z)) (nilp R z) S.f).1 (s z m).mono_f,
    z fun z m => (Serre.isZero_q _).1 (((ShortComplex.exact_iff_isZero_homology _).1 (s z m).exact).of_iso (S.mapHomologyIso _).symm),
    z fun z m => (epi_map_iff (Serre.q (nilp R z)) (nilp R z) S.g).1 (s z m).epi_g⟩

theorem isTri_pair (hx : x.1 ∈ 𝒜 g) (hy : y.1 ∈ 𝒜 g) (h : 𝔸.NoZero {x.1, y.1}) (e : a + g = b) (e' : b + g = c) :
    IsTri (biprod.lift ((𝔸.mul R x a b).app E) ((𝔸.mul R y a b).app E)) (biprod.desc ((𝔸.mul R y b c).app E) (-(𝔸.mul R x b c).app E)) := by
  let m x a b := ((twistMultiplication 𝒜 _ x a b).mapHomologicalComplex _).app E.cx
  have k {x : Subring.center B} y (hx : x.1 ∈ 𝒜 g) : m x a b ≫ m y b c = m (y * x) a c :=
    HomologicalComplex.hom_ext _ _ fun n => GrMod.hom_ext fun d => (E.cx.X n).act_comp (a := d + a) (b := d + b) (by simpa [← e]) ..
  have t := 𝔸.isTri_square h (show m x a b ≫ m y b c = m y a b ≫ m x b c by rw [k y hx, k x hy, mul_comm x y])
    (fun _ => ⟨isoModSerre_twistMultiplication hx e _, isoModSerre_twistMultiplication hx e' _⟩) fun _ => ⟨isoModSerre_twistMultiplication hy e _, isoModSerre_twistMultiplication hy e' _⟩
  let i a := ((Model.twist a).on E.complexIso).symm
  have s x a b : (𝔸.Q R).map (m x a b) ≫ (i b).hom = (i a).hom ≫ (𝔸.mul R x a b).app E := (CommSq.mk (Strict.mul E.complexIso)).vert_inv.w
  exact t.of_iso (i a) (biprod.mapIso (i b) (i b)) (i c) (by apply biprod.hom_ext <;> simp [← s]) (by apply biprod.hom_ext' <;> simp [← s])

theorem isExt_pair (hx : x.1 ∈ 𝒜 g) (hy : y.1 ∈ 𝒜 g) (h : 𝔸.NoZero {x.1, y.1}) : IsExt ((𝔸.twist R (-g)).obj E) (E ⊞ E) ((𝔸.twist R g).obj E) :=
  (𝔸.isTri_pair E hx hy h (neg_add_cancel g) (zero_add g)).isExt.iso₂ (biprod.mapIso ((𝔸.twistZero R).app E) ((𝔸.twistZero R).app E))

end RamanujanBound.Axes
