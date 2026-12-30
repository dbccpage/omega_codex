import Gln.GaussianModel.Varieties.Contraction.GradedRepresentation
import Gln.GaussianModel.Varieties.Fibre.Cubic.BoundedFamily

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Contract
open Module RamanujanBound Function Finset TensorProduct Local Local.Value

attribute [local irreducible] Value.eval Value.pure Value.map Mod.tensAct Value.sub Value.part Value.mark constAct

variable {A Λ α : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {v : Place A} [Ring Λ] [BigLength Λ] [Fintype α] {T : Blocks}
  (Z : Variety A) [e : Embedded Z T] [Jets.Base Z] (Y : Variety Qbar) [e' : Embedded Y T]

abbrev Local.Value.restrict {G : Local A} (Q : G.Value Λ) {N} (h : Q.Whole N) : G.Value Λ :=
  ⟨N, .mk' ⟨⟨fun x => (Q.op x).restrict (h x), by ext; simp⟩, fun _ _ => by ext; simp⟩ fun _ _ => by ext; simp⟩

theorem exists_barEquiv : ∃ f : Y.A ≃ₐ[Qbar] Qbar ⊗[A] Z.A, (∀ p, f (e'.reduce p) = e.bar p) ∧ ∀ y, f ((e.change e').ring y) = 1 ⊗ₜ y := by
  let _ := Algebra.compHom Y.A (algebraMap A Qbar)
  have : IsScalarTower A Qbar Y.A := .of_algebraMap_eq fun _ => rfl
  obtain ⟨f, h⟩ : ∃ f : Y.A →ₐ[Qbar] _, ∀ p, f (e'.reduce p) = e.bar p := ⟨e'.desc e.bar <| Blocks.ideal_le_ker fun i f m => by
    simpa [Embedded.bar, MvPolynomial.comp_aeval_apply, Embedded.system] using
      congrArg (Algebra.TensorProduct.includeRight (R := A) (A := Qbar)).toRingHom.toIntAlgHom (e.aeval_system i f m), by simp⟩
  let g := Algebra.TensorProduct.lift (Algebra.ofId Qbar Y.A) (⟨(e.change e').ring, Variety.Map.Linear.commutes⟩ : Z.A →ₐ[A] Y.A) fun _ _ => .all ..
  have inv : g.comp e.bar = e'.reduce := by ext; simp [g, Embedded.bar]
  exact ⟨.ofBijective f ⟨LeftInverse.injective (g := g) (e'.surjective.forall.2 fun p => h p ▸ congr($inv p)), (bar_surjective Z).forall.2 fun p => ⟨_, h p⟩⟩, h,
    e.surjective.forall.2 fun p => by rw [e.change_reduce]; exact (h _).trans (bar_map Z p)⟩

omit e e' [Jets.Base Z] in
variable {Z Y} in
theorem _root_.GaussianVarieties.Embedded.deg_le_span (e : Embedded Z T) (e' : Embedded Y T) (g) : Y.deg ((e.change e').deg g) ≤ .span Qbar ((e.change e').ring '' Z.deg g) := by
  obtain ⟨g, rfl⟩ := e.degree.surjective g
  rw [e.change_degree, e'.deg_eq]
  rintro _ ⟨f, m, rfl⟩
  rw [f.as_sum, map_sum]
  exact sum_mem fun p n => by
    rw [← mul_one (f.coeff p), ← smul_eq_mul, map_smul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (e.deg_eq g).ge ⟨_, MvPolynomial.isWeightedHomogeneous_monomial _ p 1 (m (MvPolynomial.mem_support_iff.1 n)), rfl⟩, by simp⟩)

variable (v) {Z} in
def constVec (y : Z.A) : Vec (G := v.toLocal) (fun _ => Z.A) .one (e.bounds (Layout.fixed v.toLocal T).u) := ⟨fun _ _ => y, fun _ a =>
  have ⟨J, _, x, h⟩ := (Layout.fixed v.toLocal T).small Z a fun _ => subset_rfl
  ⟨J, ‹_›, (x · · * y), fun i _ ⟨_, m, _, q⟩ => (Submodule.mem_span_range_iff_exists_fun A).2 <|
    ((Submodule.mem_span_range_iff_exists_fun A).1 (h i m)).imp fun _ k => by simp [← q, ← k, sum_mul]⟩⟩

namespace Scalars
variable {r : ℝ} (s : Scalars Λ v r) {Y}

def Gives (E : Y.Rep s.R) (M : v.Fixed Λ Z) (N : ℤ → Submodule Λ M) : Prop :=
  ∃ j, (s.mod Z E).Hom M j ∧ (s.mod Z E).Linear M.toValue j ∧ Injective j ∧ ∀ g, (s.piece Z E g).map j = N g

theorem exists_space {Q : v.Value Λ} {N} (f : Q.Fine v.π N) (θ : v.Twist) : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module Qbar V) (_ : Module s.R V) (_ : IsScalarTower Qbar s.R V)
    (ι : V →+ α → Q), Injective ι ∧ (∀ c q, ι (s.l c • q) = c • ι q) ∧ (∀ x q a, ι (s.o x • q) a = Q.op (θ.map x) (ι q a)) ∧ (∀ t, t ∈ Set.range ι ↔ ∀ a, t a ∈ N) ∧
      FinLen s.R V ∧ Fintype.card α * Jets.rlen Λ N = Jets.rlen s.R V * r := by
  obtain ⟨ρ, ho, hl⟩ := s.lift ⟨N, (Q.restrict f.whole).op.comp θ.map.toRingHom⟩ <| LinearMap.ext fun q => Subtype.ext <|
    show Q.op (θ.map v.π) q.1 = 0 by rw [← v.spare_π, θ.spare, v.spare_π, f.kill _ q.2]
  let _ : Module s.R N := .compHom N ρ
  let _ : Module Qbar N := .compHom N (algebraMap Qbar s.R)
  have : IsScalarTower Qbar s.R N := .of_compHom ..
  obtain ⟨fin, len⟩ := s.len (.refl N) fun c m => (hl c m).symm
  exact ⟨α → N, inferInstance, inferInstance, inferInstance, inferInstance, (N.subtype.compLeft α).toAddMonoidHom, Subtype.val_injective.comp_left,
    fun c q => funext fun a => congrArg Subtype.val (hl c (q a)), fun x q a => congrArg Subtype.val (ho x (q a)),
    fun t => ⟨fun ⟨q, e⟩ a => e ▸ (q a).2, fun m => ⟨fun a => ⟨_, m a⟩, rfl⟩⟩, ⟨by simp [Fibre.moduleLength_pi₂, ENNReal.mul_eq_top, (fin.1 f.fin).1]⟩,
    by rw [len]; simp [Jets.rlen, Fibre.moduleLength_pi₂, mul_assoc]⟩

variable (Y) in
theorem gives_free (V : Type) [AddCommGroup V] [Module Qbar V] [Module s.R V] [IsScalarTower Qbar s.R V] {Q : v.Value Λ} {N} (w : Q.Whole N) (θ : v.Twist) (ι : V →+ α → Q)
    (inj : Injective ι) (hl : ∀ c q, ι (s.l c • q) = c • ι q) (ho : ∀ x q a, ι (s.o x • q) a = Q.op (θ.map x) (ι q a)) (mem : ∀ t, t ∈ Set.range ι ↔ ∀ a, t a ∈ N) :
    letI L := Layout.fixed v.toLocal T
    s.Gives Z (Y.O.times s.R V) (L.weak Z ((L.sec Z Q).pi α) θ) fun g => .pi .univ fun _ => L.top Z Q N g := by
  classical
  let _ := Module.compHom V (algebraMap A Qbar)
  have : IsScalarTower A Qbar V := .of_compHom ..
  obtain ⟨φ, hφ, eφ⟩ := exists_barEquiv Z Y
  obtain ⟨E, hE⟩ : ∃ E : Z.A ⊗[A] V ≃+ Y.A ⊗[Qbar] V, ∀ y q, E (y ⊗ₜ q) = (e.change e').ring y ⊗ₜ q :=
    ⟨(TensorProduct.comm ..).toAddEquiv.trans ((AlgebraTensorModule.cancelBaseChange A Qbar Qbar V Z.A).symm ≪≫ₗ TensorProduct.comm .. ≪≫ₗ φ.symm.toLinearEquiv.rTensor V).toAddEquiv,
      fun y q => by simp [← eφ]⟩
  have ha (c : A) q a : ι (c • q) a = Q.scalar (algebraMap A _ c) (ι q a) := by simpa [scalar] using ho (algebraMap Qbar _ (algebraMap A _ c)) q a
  have ev l (y : Z.A) (q : Q) := eval_pure Q l (constVec v y) q
  obtain ⟨j, hj⟩ : ∃ j : Z.A ⊗[A] V →+ α → _, ∀ y q a, j (y ⊗ₜ q) a = Q.pure (constVec v y) (ι q a) := by
    refine ⟨liftAddHom (.mk' (fun y => ((Q.pure (constVec v y)).compLeft α).toAddMonoidHom.comp ι) fun x y => ?_) fun c y q => ?_, fun _ _ _ => rfl⟩
    · ext q a l
      change Q.eval l (Q.pure _ _) = Q.eval l (Q.pure _ _ + Q.pure _ _)
      rw [map_add, ev, ev, ev, ← LinearMap.add_apply, ← map_add, ← map_add]; congr 3; exact funext₃ fun i u _ => (l i u).map_add x y
    · ext a l
      change Q.eval l (Q.pure _ _) = Q.eval l (Q.pure _ (ι _ a))
      rw [ev, ev, ha, scalar, RingHom.comp_apply, ← v.mat_const, ← End.mul_apply, ← map_mul]
      exact congrArg (Q.op · _) (.trans (congrArg _ (funext₃ fun _ _ _ => by simp [pair, constVec, Matrix.mul_apply, mul_comm])) ((v.mat .one).map_mul _ fun _ => .of fun _ _ => c))
  have ind {P : Y.A ⊗[Qbar] V → Prop} (t : ∀ y q, P (E (y ⊗ₜ q))) (a : ∀ x y, P x → P y → P (x + y)) : ∀ x, P x :=
    E.surjective.forall.2 fun x => x.inductionOn t fun _ _ => map_add E .. ▸ a _ _
  have sm (c : s.R) y q : (Y.O.times s.R V).act c (E (y ⊗ₜ q)) = E (y ⊗ₜ (c • q)) := by rw [hE, hE]; rfl
  have eqv (c : s.R) (u : _ →+ _) (h : ∀ y q, j (y ⊗ₜ (c • q)) = u (j (y ⊗ₜ q))) : ∀ x, j (E.symm ((Y.O.times s.R V).act c x)) = u (j (E.symm x)) :=
    ind (fun y q => by rw [sm, E.symm_apply_apply, E.symm_apply_apply, h]) fun _ _ a b => by rw [LinearMap.map_add, E.symm.map_add, E.symm.map_add]; simp only [map_add, a, b]
  let f : s.mod Z (Y.O.times s.R V) →ₗ[Λ] α → _ := ⟨⟨j ∘ E.symm, (j.comp E.symm.toAddMonoidHom).map_add⟩,
    fun c => eqv (s.l c) (DistribSMul.toAddMonoidHom _ c) fun y q => funext fun a => by simp [hj, hl]⟩
  have hf x : f (E x) = j x := congrArg j (E.symm_apply_apply x)
  have lin x m : f ((s.mod Z _).op x m) = Q.tensOp _ _ _ (θ.map x) ∘ f m :=
    eqv (s.o x) ((Q.tensOp _ _ _ (θ.map x)).compLeft α).toAddMonoidHom (fun y q => funext fun a => by simp [hj, ho, op_pure]) m
  refine ⟨f, hom_of_const lin fun n y k m => ?_, lin, (injective_iff_map_eq_zero j).2 (fun x z => ?_) |>.comp E.symm.injective, fun g => le_antisymm ?_ fun t m => ?_⟩
  · refine (congrArg f (s.mod_smul Z _ y m)).trans (funext fun a => Tens.ext fun l =>
      .trans ?_ (Q.eval_smul (t := fun _ => y) ⟨_, (Layout.fixed v.toLocal T).adm_whole Z n, fun _ => k⟩ l (f m a)).symm)
    revert m
    refine ind (fun x q => ?_) fun _ _ a b => by simp only [smul_add, f.map_add, Pi.add_apply, map_add, a, b]
    rw [show _ • E _ = E ((y * x) ⊗ₜ q) by rw [hE, hE, map_mul]; rfl, hf, hf, hj, hj, ev, ev]; rfl
  · let b := Free.chooseBasis A Z.A
    refine (equivFinsuppOfBasisLeft b).map_eq_zero_iff.1 (Finsupp.ext fun p => (map_eq_zero_iff ι inj).1 (funext fun a => ?_))
    have k x : ι (equivFinsuppOfBasisLeft b x p) a = Q.eval (fun _ _ => b.coord p) (j x a) := by
      induction x with
      | tmul y q => rw [hj, eval_const (b.coord p y) fun _ => rfl, ← ha]; simp
      | add _ _ a b => simp only [map_add, Finsupp.add_apply, Pi.add_apply, a, b]
    rw [k, z]; exact map_zero _
  · rintro _ ⟨x, m, rfl⟩
    refine Variety.Mod.times_induction (M := Y.O) (P := fun x => f x ∈ Submodule.pi _ _) m (fun y m q => ?_) fun x y a b => f.map_add x y ▸ add_mem a b
    replace m := e.deg_le_span e' (g • e.unit 1) (by rwa [map_zsmul, e.change_unit])
    induction m using Submodule.span_induction generalizing q with
    | mem _ m =>
      obtain ⟨y, m, rfl⟩ := m
      intro a _; rw [← hE, hf, hj]
      exact pure_mem w.stable ((mem _).1 ⟨q, rfl⟩ a) fun i _ => Submodule.subset_span (by rwa [(Layout.fixed v.toLocal T).degree_int Z g i])
    | zero => rw [zero_tmul, f.map_zero]; exact zero_mem _
    | add _ _ _ _ a b => rw [add_tmul, f.map_add]; exact add_mem (a q) (b q)
    | smul c _ _ a => rw [smul_tmul]; exact a _
  · let b := (Layout.fixed v.toLocal T).based (X := Z) (g := fun _ => g • e.unit 1) (β := fun _ => .of (Fin _)) (Layout.adm_whole _ Z g) fun _ => finBasis ..
    choose q hq using fun k => (mem _).2 fun a => mem_sub.1 (m a trivial).1 (b.cov₁ k)
    refine ⟨∑ k, E ((finBasis A (Z.deg (g • e.unit 1)) k).1 ⊗ₜ q k), sum_mem fun k _ => ?_, funext fun a => .trans ?_ (b.sum_pure (s := t a) ?_)⟩
    · rw [hE]; exact Variety.Mod.tmul_mem_times (M := Y.O) (by simpa using! (e.change e').map_mem (finBasis A (Z.deg (g • e.unit 1)) k).2) _
    · rw [map_sum, Finset.sum_apply]; exact sum_congr rfl fun k _ => by rw [hf, hj, hq]; rfl
    · simpa only [(Layout.fixed v.toLocal T).degree_int Z g (Filter.nonempty_of_neBot v.filter.1).some] using! (m a trivial).2

variable {Z s} in
theorem Gives.sub {E : Y.Rep s.R} {M N N' z} (h : s.Gives Z E M N) (bij : Bijective fun g : ℤ => g • (e'.axes 1).deg) (k : (Layout.fixed v.toLocal T).Sheaf Z z M N') (le : N' ≤ N) :
    ∃ F : Y.Rep s.R, s.Gives Z F M N' ∧ ∃ u : F ⟶ E, Injective u.hom := by
  obtain ⟨j, hom, lin, inj, eq⟩ := h
  have act g (m : E) (n : j m ∈ N' g) (c : s.R) : j (c • m :) ∈ N' g := s.generate (P := fun c => j (c • m :) ∈ N' g)
    (fun x c => by rw [mul_smul]; exact (lin x _).symm.subst ((k.fine g).whole x _ ((j.map_smul c m).symm.subst (Submodule.smul_mem _ c n))))
    (fun _ _ a b => by rw [add_smul, j.map_add]; exact add_mem a b) c
  let S : Submodule Y.A E := {
    carrier := {m | ∀ g : ℤ, j (E.proj (g • (e'.axes 1).deg) m) ∈ N' g}
    zero_mem' _ := by rw [map_zero, j.map_zero]; exact zero_mem _
    add_mem' a b g := by rw [map_add, j.map_add]; exact add_mem (a g) (b g)
    smul_mem' y m n g := by
      have add {x y : Y.A} (a : j (E.proj (g • (e'.axes 1).deg) (x • m)) ∈ N' g) (b : j (E.proj (g • (e'.axes 1).deg) (y • m)) ∈ N' g) :
          j (E.proj (g • (e'.axes 1).deg) ((x + y) • m)) ∈ N' g := by rw [add_smul, map_add, j.map_add]; exact add_mem a b
      have zero : j (E.proj (g • (e'.axes 1).deg) ((0 : Y.A) • m)) ∈ N' g := by rw [zero_smul, map_zero, j.map_zero]; exact zero_mem _
      refine DirectSum.Decomposition.inductionOn Y.deg zero (@fun d ⟨y, p⟩ => ?_) (fun _ _ => add) y
      obtain ⟨d, rfl⟩ := bij.2 d
      rw [E.proj_smul p, ← sub_smul]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ (e.deg_le_span e' (d • e.unit 1) (x := y) (by rwa [map_zsmul, e.change_unit]))
      · rintro _ ⟨y, p, rfl⟩
        rw [← s.mod_smul Z, hom.smul ⟨_, ⟨d, le_rfl⟩, fun _ => p⟩]; simpa using (k.maps _ d).smul (fun _ => p) (n (g - d))
      · rw [zero_smul, j.map_zero]; exact zero_mem _
      · intro _ _ _ _ a b; rw [add_smul, j.map_add]; exact add_mem a b
      · intro c _ _ a; rw [smul_assoc, ← algebraMap_smul s.R]; exact act _ _ a _ }
  have mem g (m : E) (n : m ∈ E.deg (g • (e'.axes 1).deg)) : m ∈ S ↔ j m ∈ N' g := ⟨fun h => E.proj_of_mem n ▸ h g, fun h d => by
    rw [E.proj_eq_ite n]; split; (obtain rfl := bij.1 ‹_›; exact h); rw [j.map_zero]; exact zero_mem _⟩
  have := E.toMod.homog_of_proj (S := S) (bij.2.forall.2 fun g m n => (mem g _ (E.proj_mem ..)).2 (n g))
  have st c : S ≤ S.comap (E.act c) := fun m n g => by
    rw [← show E.act c (E.proj (g • (e'.axes 1).deg) m) = E.proj (g • (e'.axes 1).deg) (E.act c m) from
      DirectSum.Decomposition.inductionOn E.deg (by simp) (fun m => by rw [E.proj_eq_ite m.2, E.proj_eq_ite (E.act_mem c m.2)]; split <;> simp) (by simp +contextual) m]; exact act _ _ (n g) c
  refine ⟨E.sub S st, ⟨j ∘ₗ s.map Z (E.incl S st), hom.comp (s.hom_map Z _), fun x q => lin x q.1, inj.comp Subtype.val_injective, fun g => le_antisymm ?_ fun q n => ?_⟩,
    E.incl S st, Subtype.val_injective⟩
  · rintro _ ⟨m, n, rfl⟩; exact (mem g _ n).1 m.2
  · obtain ⟨m, p, rfl⟩ := (eq g).ge (le g n); exact ⟨⟨m, (mem g m p).2 n⟩, p, rfl⟩

omit s in
theorem exists_fam {v : ℕ → Place A} {Λ : ℕ → Type} [∀ t, Ring (Λ t)] [∀ t, BigLength (Λ t)] {r : ℕ → ℝ} (s : ∀ t, Scalars (Λ t) (v t) (r t)) (𝒰) {B}
    {Q : ∀ t, (v t).Value (Λ t)} {N : ∀ t, _} {θ : ∀ t, _} {P : ∀ t, _} (bij : Bijective fun g : ℤ => g • (e'.axes 1).deg) (p : ∀ t, 0 < r t) :
    letI L t := Layout.fixed (v t).toLocal T; letI M t := (L t).weak Z (((L t).sec Z (Q t)).pi α) (θ t)
    (∀ t, (Q t).Fine (v t).π (N t) ∧ Jets.rlen (Λ t) (N t) ≤ B * r t ∧ (L t).Sheaf Z (v t).π (M t) (P t) ∧ ∀ g : ℤ, P t g ≤ .pi .univ fun _ => (L t).top Z (Q t) (N t) g) →
    ∃ E : Fibre.Fam (e'.axes 1) (fun t => (s t).R) 𝒰, ∀ t, (s t).Gives Z (E.obj t) (M t) (P t) := fun h => by
  have k t := (s t).exists_space (α := α) (h t).1 (θ t)
  choose V _ _ _ _ ι inj hl ho mem fin len using k
  choose E k u i using fun t => ((s t).gives_free Z Y (V t) (h t).1.whole (θ t) (ι t) (inj t) (hl t) (ho t) (mem t)).sub bij (h t).2.2.1 (h t).2.2.2
  let W : Fibre.Vals Qbar (fun t => (s t).R) 𝒰 := ⟨V, fin, .of_le (tendsto_const_nhds (x := Fintype.card α * B)) (fun _ => realLength_nonneg) fun t =>
    le_of_mul_le_mul_right (by grw [← len, (h t).2.1, mul_assoc]) (p t)⟩
  exact ⟨(W.free _).below E fun b => ⟨b, fun t => Fibre.len_le_of_injective _ b (i t)⟩, k⟩

end Scalars
end GaussianVarieties.Contract
