import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.UnitFactor
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.ExplicitKernels
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.SharedEmbeddings
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.ExtensionToSubmodules

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology ValuedField Orbits Finset Function
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q Q' : Width τ} {R : (τ → Qbar) → Prop} [PolyClosed R] [Q.Linear] {κ : Type} [Finite κ] {q a : τ → Qbar}

section
variable {L L' : Lin} {P : Class L} (e : PHom P L') {f g : L.Map κ κ}

def onEnd : P.subring κ →+* L'.Map κ κ where
  toFun f := e.onMap f.1
  map_one' := e.onMap_one
  map_zero' := e.onMap_zero
  map_mul' f g := e.onMap_comp f.2 g.2
  map_add' f g := e.onMap_add f.2 g.2

theorem onMap_mul (h : f ∈ P.subring κ) (k : g ∈ P.subring κ) : e.onMap (f * g) = e.onMap f * e.onMap g := e.onMap_comp h k

theorem onMap_pow (h : f ∈ P.subring κ) (n : ℕ) : e.onMap (f ^ n) = e.onMap f ^ n := map_pow (onEnd e) ⟨f, h⟩ n

theorem onMap_sum {f : ℕ → L.Map κ κ} (h : ∀ j, f j ∈ P.subring κ) (s) : e.onMap (∑ j ∈ s, f j) = ∑ j ∈ s, e.onMap (f j) := by
  have := map_sum (onEnd e) (fun j => (⟨f j, h j⟩ : P.subring κ)) s
  exact (congrArg e.onMap (map_sum (P.subring κ).subtype (fun j => (⟨f j, h j⟩ : P.subring κ)) s)).symm.trans this

variable [Ranked L] {𝒜 : Acts Q R L} {ℬ : Acts Q' R L} {𝒥 : Acts (Q.mul Q') R L} (h : IsJoint 𝒜 ℬ 𝒥) (m : q ∈ integralFunctions₂ R)
include m

theorem isDiag_pow (d : ℕ) {n : τ → ℕ → ℕ → ℕ} (l : ∀ i u v, n i u v ≤ u + d * Q i) : IsDiag Q R fun i u v => q i ^ n i u v := fun c _ _ e =>
  mem_integers_iff_forall_short_pow.1 m (((Width.Linear.short (Q := Q)).mul (c + d)).mono (e.mono fun _ e => (l ..).trans (by linarith)))

include h

theorem IsJoint.dilate_eq : dilate κ 𝒜 q = diag κ 𝒥 fun i u _ => q i ^ u := by
  have := h.op (.monomials Q κ) (.block Q') (isOper_dilate m).block .one
  rw [Acts.op_block, ℬ.act_one, map_one, mul_one] at this
  refine this.symm.trans (congrArg _ (funext fun i => Matrix.ext fun u v => ?_))
  simp [operMatrix, mul_pow, ← Polynomial.C_pow, -map_pow, Matrix.one_apply, Matrix.diagonal_apply]; grind

theorem IsJoint.scalar_pow (j : ℕ) : each κ (weight ℬ fun i _ => q i ^ Q i) ^ j = diag κ 𝒥 fun i _ _ => q i ^ (j * Q i) := by
  have w (j) : IsWeight R fun i _ => q i ^ (j * Q i) := fun _ => mem_integers_iff_forall_short_pow.1 m (Width.Linear.short.mul j)
  rw [← h.each_weight (w j), ← map_pow]; congr 1
  induction j with
  | zero => simp
  | succ j e => simpa [pow_succ, e, add_mul, pow_add] using weight_mul (ℬ := ℬ) (w j) (w 1)

theorem IsJoint.surjective_dilate (b : Bijective (weight ℬ fun i _ => q i ^ Q i)) : Surjective (dilate κ 𝒜 q) := by
  have p := isDiag_pow (Q := Q) m 0 (n := fun _ u _ => u) (by simp)
  have p' := isDiag_pow (Q := Q) m (Nat.card κ) (n := fun i u _ => Nat.card κ * Q i - u) (by omega)
  have k := (Lin.Map.isUnit_iff.2 (bijective_each (κ := κ) b)).pow (Nat.card κ)
  have e := diag_mul (κ := κ) (𝒥 := 𝒥) p p'
  conv_rhs at e => simp only [diag, pow_mul_pow_sub _ (Fin.isLt _).le]
  rw [h.scalar_pow m, diag, ← e, ← h.dilate_eq m] at k
  exact fun y => ((Lin.Map.isUnit_iff.1 k).2 y).elim fun x e => ⟨_, (Lin.Map.mul_apply ..).symm.trans e⟩

theorem IsJoint.stair_eq (j : ℕ) : shear κ 𝒥 * carry κ 𝒥 j * each κ (weight ℬ fun i _ => q i ^ Q i) ^ j * each κ (stair Q ℬ q) =
    each κ (stair Q ℬ q) * dilate κ 𝒜 q * shear κ 𝒥 * carry κ 𝒥 j := by
  have p := isDiag_pow (Q := Q) m 0 (n := fun _ u _ => u) (by simp)
  have s : IsWeight R fun i v => q i ^ (Q i - v % Q i) := fun _ => mem_integers_iff_forall_short_pow.1 m (Width.Linear.short.mono (.of_forall fun _ => Nat.sub_le ..))
  have r := isDiag_pow (Q := Q) m j (n := fun i _ _ => j * Q i) (by simp)
  rw [h.scalar_pow m, h.dilate_eq m, stair, h.each_weight s, diag_mul s.diag p, diag_mul_shear (s.diag.mul p), carry]
  simp only [mul_assoc (shear ..)]
  rw [diag_mul (isDiag_ite _) r, diag_mul ((isDiag_ite _).mul r) s.diag, diag_mul (s.diag.mul p).shear (isDiag_ite _)]
  congr 2; ext i u v; split_ifs with e; swap; · simp
  have := Nat.mod_add_mod .. ▸ add_comm u _ ▸ e ▸ Nat.div_add_mod' (u + v % Q i) (Q i)
  have := v.mod_lt (Q.pos i); have := (v + u).mod_lt (Q.pos i)
  simp only [one_mul, mul_one, ← pow_add, add_comm u v]; congr 1; omega

end

variable {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {𝒜 : Ordinary Q R K} (J : Joint Q' 𝒜) {E F : SubField K} {S : Set Site}

theorem Shared.exists_limit {T} (φ : Shared K T F) (e : PartialFieldEmb E K') (v : e.IsValued) (l : T ⊆ S) (c : S.Countable) {U : ℕ → K'.Map Unit Unit}
    (o : ∀ n, (On S).HasMap (U n)) (u : ∀ n, (U n).act (ball 0) = ball 0) : ∃ (G : SubField K) (ψ : Shared K' S G), ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄ ⦃X'⦄,
      off S F X → E (φ X) → Tendsto (fun n => (each ι (U n)).image (e (φ X))) atTop (𝓝 X') → G X ∧ ψ X = X' := by
  have le : off S F ≤ off T F := fun _ _ _ x => ⟨x.1, On.mono x.2 (Set.compl_subset_compl.2 l)⟩
  let P := (φ.toPartialRankEmbedding.restrict le).preimage E.toClass
  let σ (n) : PartialRankEmbedding P K' := (conj (bijective_of_act (u n).ge)).compPEmb (e.toPartialRankEmbedding.comp (φ.toPartialRankEmbedding.restrict fun _ _ _ x => le x.1) fun _ _ _ x => x.2)
  have t {ι κ : Type} [Finite ι] [Finite κ] {X : ℕ → K'.Sub ι} {Y} (t : Tendsto X atTop (𝓝 Y)) {f : _ → K'.Sub κ} (c : Continuous f) := (c.tendsto _).comp t
  obtain ⟨G, ψ, r⟩ := exists_of_matching c
    { Rel X X' := P X ∧ Tendsto (σ · X) atTop (𝓝 X')
      top := ⟨P.top, by simp⟩
      inf x y := ⟨P.inf x.1 y.1, (x.2.inf_nhds y.2).congr fun n => ((σ n).map_inf x.1 y.1).symm⟩
      map f _ _ x := ⟨P.map x.1, (t x.2 (Lin.Sub.continuous_map f)).congr fun n => ((σ n).map_map f x.1).symm⟩
      comap f _ _ x := ⟨P.comap x.1, (t x.2 (Lin.Sub.continuous_comap f)).congr fun n => ((σ n).map_comap f x.1).symm⟩
      rk_eq x := tendsto_nhds_unique (((continuous_rk.tendsto _).comp x.2).congr fun n => (σ n).rk_eq x.1) tendsto_const_nhds }
    (by
      rintro ι _ g X _ f ⟨⟨x, y : E (φ X)⟩, z⟩
      have a := φ.map_perm (fun s m => f s (l m)) (le x)
      refine ⟨⟨off_perm f x, show E (φ _) from a ▸ E.perm_mem g y⟩, (t z (perm g).continuous).congr fun n => ?_⟩
      have : (perm g).onMap (U n) = U n := Lin.Map.graph_injective ((Hom.map_graph _).symm.trans (On.fixed (o n) f))
      change perm g ((each ι (U n)).image (e (φ X))) = (each ι (U n)).image (e (φ (perm g X)))
      simp [this, a, e.map_perm g y])
    fun _ _ _ _ f _ _ x θ p => tendsto_nhds_unique ((((lipschitz_test f p).continuous.tendsto _).comp x.2).congr fun n =>
      (test_each (u n) ..).trans ((v.test_eq x.1.2 θ f).trans (φ.test_eq f (le x.1.1) p))) tendsto_const_nhds
  exact ⟨G, ψ, fun _ _ _ _ x y t => r ⟨⟨x, y⟩, t⟩ x.2⟩

structure Joint.ContainsMatrices (q : τ → Qbar) (E : SubField K) : Prop where
  shear (κ : Type) [Finite κ] : shear κ J.both.toActs ∈ E.subring κ
  carry (κ : Type) [Finite κ] (j) : carry κ J.both.toActs j ∈ E.subring κ
  dilate (κ : Type) [Finite κ] : dilate κ 𝒜.toActs q ∈ E.subring κ
  kernel (κ : Type) [Finite κ] (k : ℤ) (ε) : E (kernelAt κ 𝒜.toActs (fun _ => k) ε)
  period (n l) : period Q J.long.toActs n l ∈ E.subring Unit
  stair : stair Q J.long.toActs q ∈ E.subring Unit
  scalar : (weight J.long.toActs fun i _ => q i ^ Q i) ∈ E.subring Unit
  flag (t : ℚ) : E (flag Q J.long.toActs t)

theorem Joint.on_scalar {x} (h : R x) : (On ∅).HasMap (weight J.long.toActs fun i _ => x i) := by
  have a := J.joint.kronecker (.scalar h) .one
  have b := J.joint.kronecker .one (.scalar h)
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Acts.act_one, mul_one, one_mul] at a b
  simp only [weight, ← Matrix.smul_one_eq_diagonal]
  exact J.disjoint.inter_eq ▸ On.inter (by rw [← b, a]; exact 𝒜.on_act (.scalar h)) (J.long.on_act (.scalar h))

omit [PolyClosed R] [Q.Linear] in
theorem IsUniformiser.act_one {ℬ : Ordinary Q' R K} (U : IsUniformiser Q ℬ q) : (weight ℬ.toActs fun i _ => q i ^ Q i).act (ball 0) = ball 1 := by
  simpa [Width.len] using U.act zero_le_one

theorem exists_unit {f g : K.Map Unit Unit} (o : (On S).HasMap f) (o' : (On S).HasMap g) (b : Bijective f) (h : g.act (ball 0) = f.act (ball 0)) :
    ∃ u, (On S).HasMap u ∧ u.act (ball 0) = ball 0 ∧ f * u = g :=
  ⟨(f.inv b).comp g, (o.inv b).comp o', by rw [act_comp, h, ← act_comp]; simp, by ext; simp⟩

theorem mod_act {P : Class K} {e : PartialRankEmbedding P K'} {f : K.Map κ κ} (h : f ∈ P.subring κ) :
    SameBallImagePresentation e (f.act (ball 0)) ((e.onMap f).act (ball 0)) := by
  rw [act_eq_relImage, act_eq_relImage, e.graph_onMap h]; exact .relImage h (.ball 0)

theorem onMap_integral {P : Class K} {e : PartialRankEmbedding P K'} (v : e.IsValued) {f : K.Map κ κ} (h : f ∈ P.subring κ) (i : f ∈ integral K κ) : e.onMap f ∈ integral K' κ :=
  have := (mod_act h).mono (.ball 0) v i; this

theorem act_onMap {P : Class K} {e : PartialRankEmbedding P K'} (v : e.IsValued) {f : K.Map κ κ} (h : f ∈ P.subring κ) {t} (i : f.act (ball 0) = ball t) :
    (e.onMap f).act (ball 0) = ball t := le_antisymm ((mod_act h).mono (.ball t) v i.le) ((SameBallImagePresentation.ball t).mono (mod_act h) v i.ge)

variable {J} {τ' : Scale} {P P' : Width τ'} {R' : (τ' → Qbar) → Prop} [RingClosed R'] {𝒥 : Acts (P.mul P') R' K'} {C : ℝ → K'.Sub Unit} {e : PartialFieldEmb E K'}

variable (J e 𝒥 C) in
structure Joint.Images : Prop where
  ratio : P'.Ratio P 0
  shear (κ : Type) [Finite κ] : e.onMap (shear κ J.both.toActs) = shear κ 𝒥
  carry (κ : Type) [Finite κ] (j) : e.onMap (carry κ J.both.toActs j) = carry κ 𝒥 j
  flag (t : ℚ) : e (flag Q J.long.toActs t) = C t

omit [Q.Linear] [ValuedField K'] in
theorem Joint.ContainsMatrices.isPeriods (N : J.ContainsMatrices q E) (I : J.Images 𝒥 C e) : IsPeriods 𝒥 fun n l => e.onMap (Gauss.period Q J.long.toActs n l) where
  orthogonal n := OrthogonalIdempotents.iff_mul_eq.2 fun j k => by
    rw [← onMap_mul _ (N.period ..) (N.period ..), (J.joint.isPeriods.orthogonal n).mul_eq]; split <;> simp
  rk_eq {m n} p l := by
    have s : E.HasMap _ := (E.subring _).sum_mem (t := range m) fun l _ => N.period n l
    rw [← J.joint.isPeriods.rk_eq p l, ← e.rk_eq (s.image E.top), e.map_image s E.top, onMap_sum _ (N.period n), e.map_top]
  step κ _ n l j lt := by
    have c (l) : each κ _ ∈ E.subring κ := hasMap_each (N.period n l)
    simpa only [onMap_mul, mul_mem, c, N.shear, N.carry, I.shear, I.carry, onMap_each _ (N.period ..), onMap_mul _ (c _) (mul_mem (mul_mem (N.shear κ) (N.carry κ j)) (c l))]
      using congrArg e.onMap (J.joint.isPeriods.step κ lt)

omit [ValuedField K] [ValuedField K'] in
theorem on_onMap {f : K.Map κ κ} (h : f ∈ E.subring κ) (o : (On S).HasMap f) : (On S).HasMap (e.onMap f) :=
  (congrArg (On S ·) (e.graph_onMap h)).mpr (e.on h o)

omit [Q.Linear] in
theorem IsPeriods.exists_units {c} (p : IsPeriods 𝒥 c) (r : P'.Ratio P 0) {A T : Set Site} {β ϖ D ρ : K'.Map Unit Unit} (G : Generators C T S β ϖ)
    (d : Disjoint S A) (ic : ∀ n l, c n l ∈ integral K' Unit) (oc : ∀ n l, (On T).HasMap (c n l)) (oD : (On T).HasMap D) (oρ : (On ∅).HasMap ρ)
    (bD : Bijective D) (st : β.act (ball 0) = D.act (ball 0)) (one : ρ.act (ball 0) = ball 1) : ∃ u : ℕ → K'.Map Unit Unit,
    (∀ n, (On S).HasMap (u n)) ∧ (∀ n, (u n).act (ball 0) = ball 0) ∧ ∀ {κ : Type} [Finite κ] {V Z}, On Sᶜ Z → (On A).HasMap V →
      (On (A ∪ T)).HasMap (shear κ 𝒥) → (∀ j, (On (A ∪ T)).HasMap (carry κ 𝒥 j)) →
      (∀ y, Commute y ρ → Commute y D → dilation κ 𝒥 (ρ * y) * each κ D = each κ D * V * dilation κ 𝒥 y) →
        Tendsto (fun n => (each κ (u n)).image ((shear κ 𝒥).preimage (V.preimage Z))) atTop (𝓝 ((dilation κ 𝒥 ϖ * each κ β).preimage Z)) := by
  replace oρ (S) : (On S).HasMap ρ := On.mono oρ (Set.empty_subset _)
  obtain ⟨u, ou, uu, rfl⟩ := exists_unit (On.mono oD G.le) G.on_β bD st
  obtain ⟨y, oy, uy, rfl⟩ := exists_unit (oρ _) G.on_ϖ (bijective_of_act one.ge) (G.act_ϖ.trans one.symm)
  have cy {κ : Type} [Finite κ] {f : K'.Map κ κ} (o : (On (A ∪ T)).HasMap f) : Commute (each κ y) f :=
    commute_each oy (On.compl o (by simp [d.mono_left, Set.disjoint_sdiff_left]))
  have cT {f} (o : (On T).HasMap f) : Commute y f := cy (On.inr o)
  have uY := p.act_untwist (fun n l => cT (oc n l)) ic uy
  have oY (n) : untwist c y n ∈ (On S).subring _ := Subring.sum_mem _ fun _ _ =>
    Subring.mul_mem _ (On.mono (oc ..) G.le) (Subring.pow_mem _ (On.mono oy Set.sdiff_subset) _)
  have bu := bijective_of_act uu.ge
  refine ⟨_, fun n => (ou.inv bu).comp (oY n), fun n => by rw [act_comp, uY, ← uu, ← act_comp, uu]; simp, fun {κ} _ V Z oZ oV s k key => ?_⟩
  rw [map_mul, ← mul_assoc, key y (cT (oρ _)) (cT oD)]
  simp only [Lin.Map.mul_eq_comp, Lin.Map.preimage_comp, preimage_each (S := S) (On.mono oD G.le) bD oZ]
  refine (((each κ u).continuous_preimage.tendsto _).comp (p.tendsto (fun n l => cT (oc n l)) r (cy s) (fun j => cy (k j))
    (bijective_of_act uy.ge) (fun n => bijective_of_act (uY n).ge) oY (Class.HasMap.preimage (On.compl oV d) oZ))).congr fun n => ?_
  rw [comp_apply, ← Lin.Map.mul_eq_comp, map_mul, Lin.Map.mul_eq_comp, Lin.Map.image_comp, ← Lin.Map.image_inv _ _ (bijective_each bu)]
  exact congrArg (Lin.Map.image · _) (left_inv_eq_right_inv (a := each κ u) (Lin.Map.inv_comp ..) (by rw [← map_mul, Lin.Map.mul_eq_comp]; simp))

namespace Joint.ContainsMatrices
variable (N : J.ContainsMatrices q E) (U : IsUniformiser Q J.long q) (I : J.Images 𝒥 C e)
include N U I

omit [ValuedField K'] in
theorem dilation_stair {y} (c : Commute y (e.onMap (weight J.long.toActs fun i _ => q i ^ Q i))) (d : Commute y (e.onMap (Gauss.stair Q J.long.toActs q))) :
    dilation κ 𝒥 (e.onMap (weight J.long.toActs fun i _ => q i ^ Q i) * y) * each κ (e.onMap (Gauss.stair Q J.long.toActs q)) =
      each κ (e.onMap (Gauss.stair Q J.long.toActs q)) * e.onMap (Gauss.dilate κ 𝒜.toActs q) * dilation κ 𝒥 y := by
  simp only [dilation, mul_sum, sum_mul]; refine sum_congr rfl fun j _ => ?_
  have := congrArg (e.onMap · * each κ y ^ j) (J.joint.stair_eq (κ := κ) (mem_integers_iff_forall_short_pow.2 U.powers) j)
  have a : each κ _ ∈ E.subring κ := hasMap_each N.stair
  have b : each κ _ ∈ E.subring κ := hasMap_each N.scalar
  have s := mul_mem (N.shear κ) (N.carry κ j); have t := mul_mem a (N.dilate κ)
  rw [onMap_mul _ (mul_mem s (pow_mem b j)) a, onMap_mul _ s (pow_mem b j), onMap_mul _ (N.shear κ) (N.carry κ j), onMap_pow _ b,
    onMap_mul _ (mul_mem t (N.shear κ)) (N.carry κ j), onMap_mul _ t (N.shear κ), onMap_mul _ a (N.dilate κ), I.shear, I.carry,
    onMap_each _ N.stair, onMap_each _ N.scalar] at this
  rw [map_mul, (c.symm.map _).mul_pow]
  simpa only [mul_assoc, ((d.map (each κ)).pow_left j).eq] using this

omit [ValuedField K'] in
theorem commute : Commute (e.onMap (Gauss.dilate κ 𝒜.toActs q)) (Gauss.shear κ 𝒥) := by
  have m := mem_integers_iff_forall_short_pow.2 U.powers
  rw [commute_iff_eq, ← I.shear, ← onMap_mul _ (N.dilate κ) (N.shear κ), ← onMap_mul _ (N.shear κ) (N.dilate κ), J.joint.dilate_eq m,
    diag_mul_shear (isDiag_pow m 0 (by simp))]

theorem act_stair (v : e.IsValued) {M} (h : IsStaircase C M) : M = (e.onMap (Gauss.stair Q J.long.toActs q)).act (ball 0) ∧ ball 1 ≤ M := by
  have st (t : ℚ) := And.intro ((SameBallImagePresentation.sub (N.flag t)).inf (.ball t) |>.mono (mod_act N.stair) v (U.isStaircase t).1)
    ((mod_act N.stair).mono ((SameBallImagePresentation.sub (N.flag t)).sup (.ball t)) v (U.isStaircase t).2)
  have z : C (0 : ℚ) = ⊥ := by simpa [flag_eq_bot] using (I.flag 0).symm
  have top : C (1 : ℚ) = ⊤ := by simpa [flag_one] using (I.flag 1).symm
  have mono : Monotone fun t : ℚ => C t := fun s t l => by simpa only [I.flag] using e.mono (N.flag s) (N.flag t) (monotone_flag (mod_cast l))
  simp only [I.flag] at st
  exact ⟨le_antisymm (staircase_le mono z top (fun _ => (h _).2) fun t => (st t).1) (staircase_le mono z top (fun t => (st t).2) fun _ => (h _).1),
    le_trans (by rw [top]; simp) (h (1 : ℚ)).1⟩

theorem exists_units (v : e.IsValued) {β ϖ} (G : Generators C J.long.sites S β ϖ) (d : Disjoint S 𝒜.sites) : ∃ u : ℕ → K'.Map Unit Unit,
    (∀ n, (On S).HasMap (u n)) ∧ (∀ n, (u n).act (ball 0) = ball 0) ∧ ∀ {κ : Type} [Finite κ] {Z}, On Sᶜ Z →
      Tendsto (fun n => (each κ (u n)).image ((Gauss.shear κ 𝒥).preimage ((e.onMap (Gauss.dilate κ 𝒜.toActs q)).preimage Z))) atTop
        (𝓝 ((dilation κ 𝒥 ϖ * each κ β).preimage Z)) := by
  obtain ⟨st, le⟩ := N.act_stair U I v G.act_β
  have w (n l) := isWeight_ite (R := R) fun i v => v / Q i % n = l
  have ic (n l) := onMap_integral v (N.period n l) (by rw [Gauss.period, proj]; exact weight_integral J.long (w n l))
  have oc (n l) := on_onMap (e := e) (N.period n l) (J.long.on_act (w n l).entries)
  have oD := on_onMap (e := e) N.stair (J.long.on_act (U.isWeight 1 (n := fun i v => Q i - v % Q i) (by simp [Width.len])).entries)
  have oρ := on_onMap (e := e) N.scalar (J.on_scalar (U.powers Width.Linear.short))
  obtain ⟨u, a, b, t⟩ := (N.isPeriods I).exists_units I.ratio G d ic oc oD oρ (bijective_of_act (le.trans st.le)) st (act_onMap v N.scalar U.act_one)
  refine ⟨u, a, b, fun {κ} _ Z o => ?_⟩
  have oV := on_onMap (e := e) (N.dilate κ) (𝒜.on_oper (isOper_dilate (mem_integers_iff_forall_short_pow.2 U.powers)))
  refine t o oV ?_ (fun j => ?_) fun y => N.dilation_stair (κ := κ) (y := y) U I
  · rw [← J.sites_both, ← I.shear]; exact on_onMap (N.shear κ) (hasMap_shear J.both.on_act)
  · rw [← J.sites_both, ← I.carry]; exact on_onMap (N.carry κ j) (hasMap_carry J.both.on_act j)

theorem exists_isCyclic (g : J.Generic E q a) (i : a ∈ integralFunctions₂ R) (v : e.IsValued) {β ϖ} (G : Generators C J.long.sites S β ϖ) (c : S.Countable)
    (d : Disjoint S 𝒜.sites) : ∃ φ : Shared K' S (adjoin 𝒜.toActs E (q * a)), IsCyclic e 𝒥 β ϖ φ := by
  have m := mem_integers_iff_forall_short_pow.2 U.powers
  obtain ⟨u, o, uu, t⟩ := N.exists_units U I v G d
  obtain ⟨φ, old, ker⟩ := g
  obtain ⟨F, ψ, r⟩ := φ.exists_limit e v G.le c o uu
  have A {ι : Type} [Finite ι] {X : K.Sub ι} (x : off S E X) : F X ∧ ψ X = e X := by
    have := old ⟨x.1, On.mono x.2 (Set.compl_subset_compl.2 G.le)⟩
    refine r ⟨le_adjoin _ _ _ x.1, x.2⟩ (this.symm ▸ x.1) (tendsto_const_nhds.congr fun n => ?_)
    rw [this, image_each (o n) (bijective_of_act (uu n).ge) (e.on x.1 x.2)]
  have B (κ : Type) [Finite κ] (k : ℤ) (ε) : F (kernelAt κ 𝒜.toActs (fun i => k * (q * a) i) ε) ∧
      ψ (kernelAt κ 𝒜.toActs (fun i => k * (q * a) i) ε) = (dilation κ 𝒥 ϖ * each κ β).preimage (e (kernelAt κ 𝒜.toActs (fun _ => k) ε)) := by
    have s := J.joint.surjective_dilate (κ := κ) m (bijective_of_act U.act_one.ge)
    have eq := (ker κ k ε).trans (congrArg _ (preimage_dilate (b := fun _ => k) m (intCast_mem _ k) ⟨(Lin.Map.injective_iff_surjective _ rfl).2 s, s⟩).symm)
    have z := Class.HasMap.preimage (N.dilate κ) (N.kernel κ k ε)
    refine r ⟨kernelAt_adjoin _ E _ k ε, On.compl (on_kernelAt 𝒜 (mul_mem (intCast_mem _ k) (mul_mem m i)) ε) d⟩ (eq ▸ Class.HasMap.preimage (N.shear κ) z) ?_
    rw [eq, e.map_preimage (N.shear κ) z, e.map_preimage (N.dilate κ) (N.kernel κ k ε), I.shear]
    exact t (On.compl (e.on (N.kernel κ k ε) (on_kernelAt 𝒜 (intCast_mem _ k) ε)) d)
  exact ⟨ψ.restrict (sInf_le ⟨le_of_off c fun _ _ _ x => (A x).1, fun κ _ k ε => (B κ k ε).1⟩), fun x => (A x).2, fun κ _ k ε => (B κ k ε).2⟩

end Joint.ContainsMatrices
end RankTwoForms.Integers.Gauss
