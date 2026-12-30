import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.FormalSheaf
import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.TorsionSplitting

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Tests.Filtration
open Grand Grand.GradedComplexes RamanujanBound RamanujanBound.Axes CategoryTheory Limits Function
open RamanujanBound.Descent (cone coneCongr)
open RamanujanBound.Pairing

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} [Ring R]
  {M N : GrMod 𝒜 (ModuleCat.{0} R)} {y z : Axes.Form 𝒜}

theorem exists_union {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I] (X : I ⥤ GrMod 𝒜 (ModuleCat.{0} R)) (inj : ∀ i j (f : i ⟶ j) a, Injective ((X.map f).app a)) :
    ∃ (E : _) (ι : ∀ i, X.obj i ⟶ E), (∀ i j (l : i ≤ j) a x, (ι j).app a ((X.map (homOfLE l)).app a x) = (ι i).app a x) ∧ (∀ i a, Injective ((ι i).app a)) ∧
      ∀ a y, ∃ i x, (ι i).app a x = y := by
  have c a := isColimitOfPreserves (GrMod.eval 𝒜 (ModuleCat.{0} R) a) (colimit.isColimit X)
  refine ⟨_, colimit.ι X, fun i j l a x => congr($(colimit.w X (homOfLE l)).app a x), fun i a x y e => ?_, fun a y => Concrete.isColimit_exists_rep _ (c a) y⟩
  obtain ⟨j, f, g, e⟩ := Concrete.isColimit_exists_of_rep_eq _ (c a) (i := i) (j := i) x y e
  obtain rfl := Subsingleton.elim f g
  exact inj _ _ f a e

variable [BigLength R]

theorem avoids_of_nilp (h : 𝔸.NoZero {y.x, z.x}) (nil : ∀ a (m : M.obj a), ∃ n : ℕ, ∀ b, M.act a b (z.x ^ n) m = 0) : Mods.Avoids y ((𝔸.of R).obj M) := by
  have n (g) : nilp R z.x (M.twist g) := Axes.nilp_iff.2 fun t => by
    induction t using Tot.induction with
    | of a m => exact (nil _ m).imp fun _ h => smul_of_eq_zero.2 fun _ => h _
    | add s t h k =>
      obtain ⟨⟨i, h⟩, j, k⟩ := And.intro h k
      exact ⟨i + j, by rw [smul_add, show z.x ^ (i + j) • s = 0 by rw [add_comm, pow_add, mul_smul, h, smul_zero], pow_add, mul_smul, k]; simp⟩
  have both {N : GrMod 𝒜 (ModuleCat.{0} R)} (a : nilp R y.x N) (b : nilp R z.x N) : 𝔸.negligible R N :=
    negligible_of_torsion fun i => nilp_of_mem (by simpa using ⟨y.central, z.central⟩) (by simpa using ⟨a, b⟩) (h i).choose_spec
  obtain ⟨a, b⟩ := isoModSerre_twistMultiplication (x := y.cen) (R := R) y.mem (zero_add y.g) M
  have := (𝔸.isIso_of_iff ((twistMultiplication 𝒜 _ y.cen 0 y.g).app M)).2
    ⟨both a ((nilp R z.x).prop_of_mono (kernel.ι _) (n _)), both b ((nilp R z.x).prop_of_epi (cokernel.π _) (n _))⟩
  rw [← times_of 𝔸 M y (zero_add _), isIso_comp_right_iff] at this
  exact (Mods.avoidsClass y).iso (((𝔸.twistOf R 0).app M).symm ≪≫ (𝔸.twistZero R).app _) this

theorem cone_of_exact (f : N ⟶ M) (inj : ∀ a, Injective (f.app a)) (ex : ∀ a, Exact (f.app a) (M.act a (a + y.g) y.x)) (onto : ∀ a, Surjective (M.act a (a + y.g) y.x)) :
    Nonempty (cone (Large.times (((𝔸.of R).obj M)⟦(-1 : ℤ)⟧) y.cen y.g) ≅ (𝔸.of R).obj N) := by
  obtain ⟨_, t⟩ := 𝔸.isTri_of (S := .mk f ((toTwistF 𝒜 _ y.cen y.g).app M) (GrMod.hom_ext fun a => ModuleCat.hom_ext (LinearMap.ext (ex a).apply_apply_eq_zero)))
    ((GrMod.shortExact_iff _).2 fun a => ModuleCat.shortComplex_shortExact _ (ex a) (inj a) (onto a))
  have i : cone (((𝔸.of R).obj M).times y.cen y.g) ≅ ((𝔸.of R).obj N)⟦(1 : ℤ)⟧ :=
    (coneCongr (.refl _) ((𝔸.twistOf R y.g).app M) ((toTwist_of ..).trans (Category.id_comp _).symm)).symm ≪≫ (isTri_of_mem (Pretriangulated.rot_of_distTriang _ t)).coneIso
  exact ⟨coneCongr (f := (((𝔸.of R).obj M).times y.cen y.g)⟦(-1 : ℤ)⟧') (.refl _) (((𝔸.twist R y.g).commShiftIso (-1 : ℤ)).app _).symm
    ((Large.times_shift _).symm.trans (Category.id_comp _).symm) ≪≫ ((Descent.tri_cone _).shift _).coneIso ≪≫ Functor.mapIso _ i ≪≫ shiftShiftNeg _ (1 : ℤ)⟩

end

variable {P A Λ M : Type} [Ring A] {Y : Space P} {d : ℕ} {F : Filtration Y d A} [Ring Λ] [AddCommGroup M] [Module Λ M] [Module A M] [SMulCommClass A Λ M]
  {z : P → ℝ} {W : F.Mod Λ M} (h : F.Vanishes z) {H : Y.Convex} {D D' E : Layer z H} {a b c : Y.under H}

namespace Layer

def plus (D E : Layer z H) : Layer z H := ⟨D.g + E.g, add_nonneg D.nonneg E.nonneg, _, (add_le_add D.le.choose_spec E.le.choose_spec).trans (add_smul ..).ge⟩

instance : Preorder (Layer z H) := .lift (·.g.1)
instance instNonempty : Nonempty (Layer z H) := ⟨0, le_rfl, 0, by simp⟩
instance instIsDirectedOrder : IsDirectedOrder (Layer z H) := ⟨fun D E => ⟨D.plus E, le_add_of_nonneg_right (a := D.g.1) E.nonneg, le_add_of_nonneg_left (a := E.g.1) D.nonneg⟩⟩

theorem to_sub (l : a.1 ≤ b) (e : a - D.g = b - E.g) : D.To E a b := ⟨l, (congrArg Subtype.val e).le⟩
theorem to_quot (l : E.g.1 ≤ D.g) (e : a = b) : D.To E a b := e ▸ ⟨le_rfl, sub_le_sub_left l _⟩

end Layer

namespace Mod
variable (W) in
def link (l : D.To E a b) : W.Quot D a →ₗ[Λ] W.Quot E b := Submodule.mapQ _ _ (Submodule.inclusion (W.mono l.1)) fun _ m => W.mono l.2 m

omit [SMulCommClass A Λ M] in
theorem Has.link {x : W.Quot D a} {v} (k : W.Has D x v) (l : D.To E a b) : W.Has E (W.link l x) v := by obtain ⟨m, rfl⟩ := k; exact ⟨_, rfl⟩

namespace ExactCoefficientFunctor
variable {R : Type} [Ring R] [BigLength R] (V : W.ExactCoefficientFunctor z H R)

def link (l : D.To E a b) : (V.mod h D).obj a ⟶ (V.mod h E).obj b :=
  V.Φ.map (X := ⟨_, V.mem D a⟩) (Y := ⟨_, V.mem E b⟩) (ObjectProperty.homMk (ModuleCat.ofHom (W.link l)))

theorem link_link (l : D.To E a b) (k : E.To D' b c) (x) : V.link h k (V.link h l x) = V.link h ⟨l.1.trans k.1, l.2.trans k.2⟩ x :=
  have : V.link h l ≫ V.link h k = V.link h ⟨l.1.trans k.1, l.2.trans k.2⟩ :=
    (V.Φ.map_comp ..).symm.trans (congrArg V.Φ.map (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (Submodule.quot_hom_ext _ _ _ fun _ => rfl))))
  congr($this x)

theorem link_exact (l : D.To E a b) (k : E.To D' b c) (e₁ : a - D.g = b - E.g) (e₂ : b = c) (e₃ : c - D'.g = a) :
    Injective (V.link h l) ∧ Exact (V.link h l) (V.link h k) ∧ Surjective (V.link h k) := by
  subst e₂
  have ex : Exact (W.link l) (W.link k) := fun x => by
    have q : b.1 - D'.g = a := congrArg Subtype.val e₃
    refine ⟨fun o => ?_, fun ⟨y, o⟩ => ?_⟩
    · obtain ⟨v, p⟩ := exists_has x
      exact ⟨_, (Has.link ⟨q ▸ (p.link k).eq_zero.1 o, rfl⟩ l).eq p rfl⟩
    · obtain ⟨v, p⟩ := exists_has y
      exact o ▸ ((p.link l).link k).eq_zero.2 (q ▸ p.fst)
  let S : ShortComplex V.Q.FullSubcategory := .mk (X₁ := ⟨_, V.mem D _⟩) (X₂ := ⟨_, V.mem E _⟩) (X₃ := ⟨_, V.mem D' _⟩)
    (ObjectProperty.homMk (ModuleCat.ofHom (W.link l))) (ObjectProperty.homMk (ModuleCat.ofHom (W.link k)))
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext ex.linearMap_comp_eq_zero))
  have s : (S.map V.Φ).ShortExact := by
    suffices Injective (W.link l) ∧ Surjective (W.link k) from
      (ShortExact.reflects_shortExact_of_faithful V.Q.ι (ModuleCat.shortComplex_shortExact (S.map V.Q.ι) ex this.1 this.2)).map_of_exact V.Φ
    refine ⟨(injective_iff_map_eq_zero _).2 fun x o => ?_, fun x => ?_⟩ <;> obtain ⟨v, p⟩ := exists_has x
    · exact p.eq_zero.2 (W.mono (congrArg Subtype.val e₁).ge ((p.link l).eq_zero.1 o))
    · exact ⟨_, (Has.link (D := E) ⟨p.fst, rfl⟩ k).eq p rfl⟩
  exact ⟨s.moduleCat_injective_f, (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 s.exact, s.moduleCat_surjective_g⟩

theorem act_eq {g : Y.under H} (p : 0 ≤ g.1) (e : b - a = g) : ∃ l : D.To D a b, (V.mod h D).act a b ((h.hat.cox H).form g).x = V.link h l := by
  have le : a.1 ≤ b := sub_nonneg.1 (p.trans (congrArg Subtype.val e).ge)
  have l : D.To D a b := ⟨le, sub_le_sub_right le _⟩
  have k : (W.layer h D).act a b ((h.hat.cox H).form g).x = ModuleCat.ofHom (W.link l) := ModuleCat.hom_ext <| LinearMap.ext fun x => by
    obtain ⟨v, q⟩ := exists_has x
    rw [show ((h.hat.cox H).form g).x = h.hat.of g (.C 1) from ite_eq_left p]
    exact (q.smul h e (F.one p)).eq (q.link l) (one_smul ..)
  exact ⟨l, congrArg V.Φ.map (ObjectProperty.hom_ext _ k)⟩

theorem act_zero {g : Y.under H} (p : D.g.1 ≤ g) : (V.mod h D).act a b ((h.hat.cox H).form g).x = 0 := by
  by_cases e : g + a = b
  swap; · exact GrMod.act_of_ne _ ((h.hat.cox H).form g).mem e
  obtain ⟨l, k⟩ := V.act_eq h (D := D) (D.nonneg.trans p) (sub_eq_of_eq_add e.symm)
  have z : W.link l = 0 := LinearMap.ext fun x => let ⟨v, q⟩ := exists_has x; (q.link l).eq_zero.2 (W.mono (by rw [← e, le_sub_iff_add_le']; exact add_le_add p le_rfl) q.fst)
  exact k.trans ((congrArg V.Φ.map (ObjectProperty.hom_ext _ (ModuleCat.hom_ext z))).trans (V.Φ.map_zero ..))

def poles : Layer z H ⥤ GrMod (h.hat.deg H) (ModuleCat.{0} R) where
  obj D := (V.mod h D).twist D.g
  map f := V.modMap h (Layer.to_sub f.le (by simp))
  map_id D := GrMod.hom_ext fun a => .trans (congrArg V.Φ.map (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (by exact Submodule.quot_hom_ext _ _ _ fun _ => rfl))))
    (V.Φ.map_id ⟨_, V.mem D (a + D.g)⟩)
  map_comp _ _ := (V.modMap_comp h ..).symm

theorem exists_torsion : ∃ X : GrMod (h.hat.deg H) (ModuleCat.{0} R),
    (∀ a (m : X.obj a), ∃ D : Layer z H, ∀ g : Y.under H, D.g.1 ≤ g → ∀ b, X.act a b ((h.hat.cox H).form g).x m = 0) ∧ ∀ D : Layer z H,
    Nonempty (cone (Large.times ((((h.hat.axes H).of R).obj X)⟦(-1 : ℤ)⟧) ((h.hat.cox H).form D.g).cen ((h.hat.cox H).form D.g).g) ≅ V.obj h D D.g) := by
  obtain ⟨X, ι, same, inj, onto⟩ := exists_union (V.poles h) fun D E f a =>
    (V.link_exact h (a := a + D.g) (b := a + E.g) (D' := ⟨E.g - D.g, sub_nonneg.2 f.le, _, (sub_le_self _ D.nonneg).trans E.le.choose_spec⟩)
      (Layer.to_sub (add_le_add le_rfl f.le) (by simp)) (Layer.to_quot (sub_le_self _ D.nonneg) rfl) (by simp) rfl (by dsimp only; abel)).1
  have comm (D a b s) (x : (V.mod h D).obj (a + D.g)) : X.act a b s ((ι D).app a x) = (ι D).app b ((V.mod h D).act (a + D.g) (b + D.g) s x) := by
    first | exact congr($((ι D).comm a b s) x) | exact congr($((ι D).comm a b s) x).symm
  replace same (D E : Layer z H) (le : D.g.1 ≤ E.g) (a) (l : D.To E (a + D.g) (a + E.g)) (x) : (ι E).app a (V.link h l x) = (ι D).app a x := same D E le a x
  refine ⟨X, fun a m => ?_, fun D => ?_⟩
  · obtain ⟨D, x, rfl⟩ := onto a m
    exact ⟨D, fun g l b => by rw [comm, V.act_zero h l]; exact map_zero _⟩
  have left (E : Layer z H) : D.g.1 ≤ (D.plus E).g := le_add_of_nonneg_right E.nonneg
  have right (E : Layer z H) : E.g.1 ≤ (D.plus E).g := le_add_of_nonneg_left D.nonneg
  have up {D E : Layer z H} (le : D.g.1 ≤ E.g) (a) : D.To E (a + D.g) (a + E.g) := Layer.to_sub (add_le_add le_rfl le) (by simp)
  have ex (E a) := V.link_exact h (up (left E) a) (Layer.to_quot (right E) (add_assoc a D.g E.g).symm) (by simp) (add_assoc ..).symm (by simp)
  have act (E : Layer z H) (a) := V.act_eq h (D := E) (a := a + E.g) (b := a + D.g + E.g) D.nonneg (by abel)
  refine cone_of_exact (ι D) (inj D) (fun a m => ⟨fun o => ?_, ?_⟩) fun a (m : X.obj (a + D.g)) => ?_
  · obtain ⟨E, x, rfl⟩ := onto a m
    change X.act a (a + D.g) _ _ = 0 at o
    rw [comm, (act E a).choose_spec] at o
    obtain ⟨y, e⟩ := ((ex E a).2.1 (V.link h (up (right E) a) x)).1 ((V.link_link h ..).trans (inj E _ (o.trans (map_zero _).symm)))
    exact ⟨y, (same _ _ (left E) a (up (left E) a) y).symm.trans ((congrArg _ e).trans (same _ _ (right E) ..))⟩
  · rintro ⟨x, rfl⟩
    refine (comm D a (a + D.g) _ x).trans ?_
    rw [V.act_zero h le_rfl]; exact map_zero _
  obtain ⟨E, x, rfl⟩ := onto _ m
  obtain ⟨y, rfl⟩ := (ex E a).2.2 x
  refine ⟨(ι (D.plus E)).app a y, (comm _ a (a + D.g) _ y).trans (.trans (congrArg _ ?_) (same _ _ (right E) _ (up (right E) _) _))⟩
  rw [(act _ a).choose_spec, link_link]

open Cox in
theorem isComplete [NeZero d] [Algebra ℚ R] (mem : z ∈ Y.under H) {O : (h.hat.sheaves H R).Formal z} (e : ∀ D : Layer z H, O.cone D.g = ob (V.finite h D 0)) :
    O.IsComplete := by
  obtain ⟨X, nil, cones⟩ := V.exists_torsion h
  refine (h.hat.cox H).isComplete _ (z := z) (E := .mk ((((h.hat.axes H).of R).obj X)⟦(-1 : ℤ)⟧)) ⟨(h.hat.cox H).mem_div.2 ⟨⟨z, mem⟩, rfl⟩, h.nonneg⟩ (fun u a b => ?_) fun w apart => ?_
  · obtain ⟨D, rfl⟩ : ∃ D : Layer z H, D.g.1 = u := by
      obtain ⟨⟨g, p, rfl⟩, c, -, l⟩ := And.intro ((h.hat.cox H).of_eff a) b
      exact ⟨⟨g, p, ⌈c⌉₊, fun p => (le_of_abs_le (l p)).trans (by simpa using mul_le_mul_of_nonneg_right (Nat.le_ceil c) (h.nonneg p))⟩, rfl⟩
    rw [show (h.hat.cox H).deg D.g = D.g from (h.hat.cox H).deg_ord D.g]
    exact (congrArg Big.of (e D)).trans ((Big.of_isoClass _).trans (Big.mk_eq.2 ⟨(Functor.mapIso _ (cones D).some ≪≫ V.twistIso h D (add_neg_cancel D.g)).symm⟩))
  refine Big.has_mk (Mods.avoidsClass _) ((Mods.avoidsClass _).shift _ (avoids_of_nilp ((h.hat.cox H).noZero (g' := ⟨z, mem⟩) apart) fun a m => ?_))
  obtain ⟨⟨g, _, n, l⟩, k⟩ := nil a m
  have := k ((n : ℝ) • ⟨z, mem⟩) (l.trans (Nat.cast_smul_eq_nsmul ℝ n z).ge)
  rw [(h.hat.cox H).form_smul h.nonneg] at this
  have pow (y : Axes.Form (h.hat.deg H)) (n : ℕ) : (y ^ n).x = y.x ^ n := by
    induction n with
    | zero => simp only [pow_zero]; rfl
    | succ n ih => rw [pow_succ, pow_succ, ← ih]; rfl
  exact ⟨n, pow _ n ▸ this⟩

end ExactCoefficientFunctor
end Mod
end FormsAsCovers.Tests.Filtration
