import Gln.GaussianModel.Varieties.Fibre.LargePlace.JetKernel
import Gln.GaussianModel.Cohomology.Complexes.Support.Sheaves

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Module RamanujanBound RamanujanBound.Variety Function Finset GaussianCohomology GaussianFoundations.Laurent Jets
open CategoryTheory hiding Mod

variable {A I : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] {S T : Blocks} {X Y : Variety A} [e : Embedded X S] [base : Base X] [f : Embedded Y T]
  {p : I → ℕ} {u : I → S.ι → ℕ} {W : I → ℝ} {a : ℕ}

variable [Algebra A Qbar] {K : Type} [Ring K] [Algebra Qbar K] [Norm K] [Neumann K] {v : I → Type} [∀ i, Fintype (v i)] [∀ i, DecidableEq (v i)] {θ : Action A K K v}
  (H : θ.HasLargeCharacteristic p) (Z : Variety Qbar) [e' : Embedded Z S]

omit [Algebra A Qbar] in
theorem change_fst {k : Type} [CommRing k] [Algebra A k] {Z : Variety k} [e' : Embedded Z S] (x) : ((Embedded.prod (e := e) (e' := e)).change (Embedded.prod (e := e') (e' := e'))).ring ((X.fst X).ring x) = (Z.fst Z).ring ((e.change e').ring x) := by
  obtain ⟨f, rfl⟩ := e.surjective x
  have val {k} [CommRing k] {X : Variety k} (e : Embedded X S) (v : S.Var) : (X.fst X).ring (e.reduce (.X v)) = (Embedded.prod (e := e) (e' := e)).reduce (.X ⟨.inl v.1, v.2⟩) :=
    .symm (MvPolynomial.aeval_X ..)
  induction f using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.algHom_C, Map.Linear.commutes]; rfl
  | add _ _ a b => simp only [map_add, a, b]
  | mul_X _ v a =>
    simp only [map_mul, a]
    refine congrArg _ ((congrArg _ (val e v)).trans ((Embedded.change_system (S := S.prod S) _ _ (.inl v.1) v.2).trans ((val e' v).symm.trans (by simp))))

theorem minor_eq {k : Type} [CommRing k] {X : Variety k} (e : Embedded X S) (i a b) : e.minor i a b = letI x := (Embedded.prod (e := e) (e' := e)).system
    (x (.inl i)).val a * (x (.inr i)).val b - (x (.inl i)).val b * (x (.inr i)).val a :=
  by
  have l (j) : ((Embedded.prod (e := e) (e' := e)).system (.inl i)).val j = (X.fst X).ring ((e.system i).val j) := MvPolynomial.aeval_X ..
  have r (j) : ((Embedded.prod (e := e) (e' := e)).system (.inr i)).val j = (X.snd X).ring ((e.system i).val j) := MvPolynomial.aeval_X ..
  rw [l, l, r, r]; rfl

variable {Z} in
theorem diagonal_le {z : (Z.prod Z).Point} (h : ∀ k a b, e'.minor k a b ∈ z.ideal) : ((Map.id Z).pair (.id Z)).imageIdeal ≤ z.ideal := le_of_forms fun s m => by
  let ψ := z.coords.eval
  have ker {f} : ψ f = 0 ↔ f ∈ z.ideal := Ideal.algebraMap_residueField_eq_zero
  let x := (Embedded.prod (e := e') (e' := e')).system
  have l (i j) : (x (.inl i)).val j = (Z.fst Z).ring ((e'.system i).val j) := MvPolynomial.aeval_X ..
  have r (i j) : (x (.inr i)).val j = (Z.snd Z).ring ((e'.system i).val j) := MvPolynomial.aeval_X ..
  choose c eq using fun i => exists_mul_of_minors (v := (ψ <| (x (.inl i)).val ·)) (w := (ψ <| (x (.inr i)).val ·))
    (fun h => z.relevant (Embedded.prod.irr_le_iff.2 ⟨.inl i, fun j => ker.1 congr($h j)⟩)) fun a b => by simpa only [minor_eq, map_sub, map_mul, sub_eq_zero] using ker.2 (h i a b)
  refine ker.1 <| (map_eq_prod_mul Embedded.prod (φ := ψ.comp ((Z.fst Z).alg.comp ((Map.id Z).pair (.id Z)).alg)) (c := Sum.elim 1 c) (fun i j => ?_) s.mem).trans <|
    mul_eq_zero_of_right _ (show ψ ((Z.fst Z).ring (((Map.id Z).pair (.id Z)).ring s.val)) = 0 by rw [show ((Map.id Z).pair (.id Z)).ring s.val = 0 from Ideal.toIdeal_homogeneousCore_le _ _ m, map_zero, map_zero])
  change ψ ((x i).val j) = Sum.elim (fun _ => 1) c i * ψ ((Z.fst Z).ring (((Map.id Z).pair (.id Z)).ring ((x i).val j)))
  obtain i | i := i
  · rw [l, pair_fst]; exact (one_mul _).symm
  · refine (eq i j).trans ?_; rw [r, l, pair_snd]; rfl

variable {Z} in
theorem fwdDiff_twist (ℓ : Dual ℝ (ClassSpace Z K)) (g : Z.G) (r : ℕ) (x) :
    (fwdDiff 1)^[r] (fun n : ℕ => ℓ (ClassSpace.twist (n • g) x)) = fun n => ℓ (ClassSpace.twist (n • g) (((ClassSpace.twist g - 1) ^ r : ClassSpace Z K →L[ℝ] _) x)) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [iterate_succ_apply', ih, pow_succ']; ext; simp [fwdDiff, ClassSpace.twist_twist, add_smul, add_comm]

variable {Z} in
theorem poly_twist (ℓ : Dual ℝ (ClassSpace Z K)) (x) (g : Z.G) : (fwdDiff 1)^[Z.dim + 1] (fun n : ℕ => ℓ (ClassSpace.twist (n • g) x)) = 0 := by
  rw [fwdDiff_twist, ← ClassSpace.chern_pow_top Z.dim.le_succ, ClassSpace.chern_pow _ Z.dim.lt_succ_self]; ext; simp

theorem eq_of_eventually {r s : ℕ} {f g : ℕ → ℝ} (a : (fwdDiff 1)^[r] f = 0) (b : (fwdDiff 1)^[s] g = 0) (h : ∀ᶠ n in atTop, f n = g n) : f 0 = g 0 := by
  let D : End ℤ (ℕ → ℝ) := fwdDiff_aux.fwdDiffₗ ℕ ℝ 1
  have z : D^[r + s] (f - g) = 0 := by
    rw [iterate_map_sub, iterate_add_apply _ _ _ g, add_comm, iterate_add_apply, show D^[r] f = 0 from a, show D^[s] g = 0 from b]; simp [iterate_map_zero]
  obtain ⟨n, k⟩ := h.exists
  exact sub_eq_zero.1 ((eq_of_bounded z ⟨0, h.mono (by simp +contextual)⟩ n).symm.trans (sub_eq_zero.2 k))

include e' in
variable {Z} in
theorem polarises_of_ample (z : Z.Point) {g} (h : Z.Ample g) : Z.Polarises g := by
  obtain ⟨⟨n, a, m, ne⟩, v, rfl⟩ := (h z (-e'.unit 1)).exists, e'.degree.surjective g
  obtain ⟨u, eq⟩ := e'.mem_cone.1 (by_contra fun c => ne (e'.eq_zero_of_notMem m c ▸ zero_mem _))
  have pos (k) : 0 < v k := pos_of_mul_pos_right (a := (n : ℤ)) (by have := congr(e'.degree.symm $eq k); simp [Embedded.unit] at this; omega) n.cast_nonneg
  convert e'.polarises (u := (v · |>.toNat)) (by simpa)
  exact congrArg e'.degree (funext fun k => (Int.toNat_of_nonneg (pos k).le).symm)

namespace Action.HasLargeCharacteristic

theorem sums_twist (ℓ : Dual ℝ (ClassSpace Z K)) {o : I → X.G} (s : Slow p o) : Sums (X := X) p (size v) fun E => ℓ (H.cl Z fun i => (E i).twist (o i)) := fun _ _ _ b x =>
  (congrArg ℓ (H.sums Z (b.twist s) fun i => (gentle_twist (s.cone i)).seq (x i))).trans (map_add ..)

theorem cl_fst {E : I → (X.prod X).Mod} (b : Big p (size v) E) : H.cl Z ((X.fst X).push <| E ·) = ClassSpace.push (Z.fst Z) (H.cl (Z.prod Z) E) := by
  obtain ⟨N, -, val, h⟩ := H.exists_sheaf (Z.prod Z) E
  have pol := e'.polarises (u := 1) fun _ => one_pos
  have cone {g} (c : g ∈ e'.cone) : (Z.fst Z).deg g ∈ (Embedded.prod (e := e') (e' := e')).cone := e'.mem_cone_prod.2 ⟨c, zero_mem _⟩
  rw [H.cl_of h, ClassSpace.push_cl _ (h.isSheaf b) pol (h.regular b (cone (e'.unit_mem_cone 1)) (cone (zero_mem _)))]
  refine .trans ?_ (Rep.like_of_ray (g := 0) (Rep.pushMap N.toH (Z.fst Z)) pol.ample fun n => ?_).cl
  swap
  · have good := (h.good b.nice).at (h := (Z.fst Z).deg (0 + n • e'.unit 1)) (by rw [sub_zero]; exact cone (by simp))
    refine ⟨(injective_iff_map_eq_zero _).2 fun m z => Rep.Part.ext ((Z.fst Z).push_eq m.mem (zero_mem _) (.trans (good.eq_zero ((Z.fst Z).fromPush_mem m.mem) <| toH_eq_zero.1 <|
      ((Z.fst Z).fromPush_pushMap N.toH.mod _).symm.trans (congr((Z.fst Z).fromPush _ ($z).val).trans (map_zero _))) (map_zero _).symm)), fun c => ?_⟩
    obtain ⟨m, k, z⟩ := good.exists ((Z.fst Z).fromPush_mem c.mem)
    obtain ⟨x, l, rfl⟩ := ((Z.fst Z).bijOn_fromPush N.toMod _).surjOn k
    exact ⟨⟨x, l⟩, Rep.Part.ext ((Z.fst Z).push_eq (((Z.fst Z).pushMap N.toH.mod).map_mem l) c.mem (((Z.fst Z).fromPush_pushMap ..).trans z))⟩
  let t (i) : (X.fst X).push (E i) →ₗ[A] E i := ⟨((X.fst X).fromPush (E i)).toAddHom, (X.fst X).fromPush_smul⟩
  have lin (M : Z.Rep K) (f : M →+ N) (h : ∀ r m, f (M.act r m) = N.act r (f m)) : ∃ g : M →ₗ[K] N, ⇑g = f := ⟨⟨f.toAddHom, h⟩, rfl⟩
  obtain ⟨ι, hι⟩ := lin (N.push (Z.fst Z)) ((Z.fst Z).fromPush N.toMod).toAddMonoidHom fun r => (Z.fst Z).fromPush_pushMap (N.op r)
  refine H.cl_eq (N := N.push (Z.fst Z)) (val := val ∘ₗ ι) (T := fun w => θ.span fun i => (E i).deg ((X.fst X).deg (p i • e.unit w)))
    (Φ := fun x => mul K E ((X.fst X).ring x ^ p ·)) ⟨fun w => ?_, fun x m => by
      simp only [LinearMap.comp_apply, hι]
      refine (congrArg val (((Z.fst Z).fromPush N.toMod).map_smulₛₗ ((e.change e').ring x) m)).trans ?_
      rw [← change_fst]; exact h.smul _ _⟩ (Fibre.push K t) (fun w => ?_) fun s x => ?_
  · change Set.BijOn (val ∘ ι) _ _
    rw [hι]
    refine .comp (g := val) ?_ ((Z.fst Z).bijOn_fromPush N.toMod _)
    have one : (Z.fst Z).deg (e'.unit w) = (Embedded.prod (e := e') (e' := e')).unit (Sum.elim w 0) := Prod.ext rfl e'.unit_nought.symm
    have two (n : ℕ) : (X.fst X).deg (n • e.unit w) = n • (Embedded.prod (e := e) (e' := e)).unit (Sum.elim w 0) := Prod.ext rfl (smul_eq_zero_of_right n e.unit_nought).symm
    simp only [one, two]; exact h.bij _
  · have eq (i) : (((X.fst X).push (E i)).deg (p i • e.unit w)).map (t i) = (E i).deg _ := SetLike.coe_injective ((X.fst X).bijOn_fromPush (E i) _).image_eq
    simpa only [eq] using θ.injOn (f := t) (W := fun i => ((X.fst X).push (E i)).deg (p i • e.unit w)) (fun _ => (X.fst X).fromPush_injective _ fun _ _ => congrArg Prod.fst)
      (by simpa only [eq] using! b.bounded ((slow_prime w).pair slow_zero))
  · simp only [mul, push_push]
    exact congrArg (Fibre.push K · s) (funext fun i => LinearMap.ext fun m => (((X.fst X).fromPush (E i)).map_smulₛₗ _ m).trans (by rw [map_pow]; rfl))

variable {Z} in
theorem exists_push {E : I → X.Mod} {Y : Variety Qbar} [f : Embedded Y T] (φ : Map Y Z) [φ.Linear] [imm : φ.IsClosedImmersion] (back : Map Z Y) (onto : Surjective φ.deg) (s : Set X.A)
    (dies : ∀ x ∈ s, (∃ w, x ∈ X.deg (e.unit w)) ∧ ∃ c, ∀ i, ∃ n ≤ c * p i, AnnihilatesPositiveDegrees (E i) (x ^ n))
    (cut : ∀ z : Z.Point, (∀ x ∈ s, (e.change e').ring x ∈ z.ideal) → φ.imageIdeal ≤ z.ideal) : ∃ c, H.cl Z E = ClassSpace.push φ c := by
  obtain ⟨N, low, val, h⟩ := H.exists_sheaf Z E
  obtain _ | ⟨⟨y⟩⟩ := isEmpty_or_nonempty Z.Point
  · exact ⟨0, by rw [H.cl_of h, map_zero, ClassSpace.cl_of_null ((Mod.null_iff _).2 (Set.eq_empty_of_isEmpty _))]⟩
  have : Cut.Immersion φ := @Cut.Immersion.mk _ _ _ _ _ imm.affine onto ((Submodule.mkQ_surjective _).forall.2 <| Mod.apply_mem_torsion (Mod.toQuot _ (Cut.structureSheafUnit φ).hom.range) fun x m =>
    (surjOn_iff.1 imm.surjOn x trivial m).imp fun a => And.imp_right (Submodule.Quotient.mk_eq_zero (Cut.structureSheafUnit φ).hom.range (x := a • m)).2) fun p => polarises_of_ample (back.pt y) fun y =>
      onto.forall.2 fun a => (p.ample (φ.pt y) a).mono fun n ⟨s, m, z⟩ => ⟨φ.ring s, by simpa using φ.map_mem m, mt (φ.mem_pt m).2 z⟩
  obtain ⟨c, eq⟩ := ClassSpace.exists_sum_push (fun _ : Unit => φ) N fun z m => Set.mem_iUnion.2 ⟨(), le_trans (le_of_forms fun s m =>
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨_, s.mem⟩ ((Cut.mem_idealOf φ s).1 m)) <| cut z fun x k => by_contra fun n => by
    obtain ⟨⟨w, k⟩, c, dies⟩ := dies x k
    replace k := e.change_unit e' w ▸ (e.change e').map_mem k
    refine N.toMod.notMem_supp.2 (fun m => ⟨⟨_, _, Z.pow_mem k c⟩, mt (z.isPrime.mem_of_pow_mem c) n, low.induction m (fun t m l => ?_) (by simp +contextual)⟩) m
    refine (h.bij (c • w + t)).injOn (N.smul_mem' (Z.pow_mem k c) l (by rw [e'.unit_plus, e'.unit_times])) (zero_mem _) ?_
    change val ((e.change e').ring x ^ c • m) = _
    rw [← map_pow, h.smul, map_zero]
    refine θ.push_eq_zero ((h.bij t).mapsTo l) fun i m k => show (x ^ c) ^ p i • m = 0 from ?_
    obtain ⟨n, l, dies⟩ := dies i
    rw [← pow_mul, ← pow_sub_mul_pow x l, mul_smul, dies _ (e.smul_mem_cone ..) m k, smul_zero]⟩
  exact ⟨c (), (H.cl_of h).trans (by simpa using eq)⟩

theorem jets_twist {E : I → X.Mod} (b : Big p W E) (s : Scaled p u) (R : TwistLargeForKernels X a) {w} (ne : w ≠ []) (l : ∀ d ∈ w, 2 * a ≤ d)
    (eq : size v = fun i => W i * S.vol (u i ·) ^ w.length) {o : I → X.G} (outer : Slow p o) (j) :
    H.cl Z (fun i => ((jetsOf X (u i) a w).obj ((E i).twist (p i • e.unit j))).twist (o i)) = ClassSpace.twist (e'.unit j) (H.cl Z fun i => ((jetsOf X (u i) a w).obj (E i)).twist (o i)) := by
  refine eval_apply_injective ℝ (LinearMap.ext fun ℓ => ?_)
  have sums (ℓ : Dual ℝ (ClassSpace Z K)) : Sums (X := X) p (fun i => W i * S.vol (u i ·) ^ w.length) fun E => ℓ (H.cl Z fun i => (E i).twist (o i)) := eq ▸ H.sums_twist Z ℓ outer
  suffices ∃ x, ∀ (ℓ : Dual ℝ (ClassSpace Z K)) j, ℓ (H.cl Z fun i => ((jetsOf X (u i) a w).obj ((E i).twist (p i • e.unit j))).twist (o i)) = ℓ (ClassSpace.twist (e'.unit j) x) from
    have ⟨x, h⟩ := this; (h ℓ j).trans <| .trans (by simp) <| (h (ℓ ∘ₗ (ClassSpace.twist (e'.unit j) : ClassSpace Z K →L[ℝ] _)) 0).symm.trans <|
      ((sums _).jets s R.1 l).iso (b.twist (slow_prime 0)) b fun i => Mod.isoOf _ _ (.refl _ _) fun _ _ m => (E i).mem_of_eq m (by simp)
  obtain ⟨d, w, rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨N, big, dies, val⟩ := b.exists_kernel s R d w l
  simp only [mul_assoc, ← pow_succ] at big val
  replace big : Big p (size v) N := eq ▸ big
  obtain ⟨c, ge⟩ := s.ge
  let t := w.length * a * c
  let g (i) := p i • e.unit (fun _ => t) - w.length • a • e.unit (u i)
  have slow : Slow p g := ⟨t, fun i => ⟨fun k => t * p i - w.length * a * u i k, eq_sub_of_add_eq <| by
    rw [smul_smul, ← e.unit_times, ← e.unit_times, ← e.unit_plus]
    exact congrArg _ (funext fun k => (Nat.sub_add_cancel ((Nat.mul_le_mul_left _ (ge i k)).trans (mul_assoc ..).ge)).trans (mul_comm ..)), fun _ => Nat.sub_le ..⟩⟩
  obtain ⟨x, diag⟩ := H.exists_push (E := fun i => (N i).twist (o i, g i)) ((Map.id Z).pair (.id Z)) (Z.fst Z) (fun g => ⟨(g, 0), add_zero g⟩) {x | ∃ k a b, e.minor k a b = x} (by
    rintro _ ⟨k, x, y, rfl⟩
    refine ⟨⟨Sum.elim (Pi.single k 1) (Pi.single k 1), (X.prod X).O.mem_of_eq (e.minor_mem k x y) (Prod.ext (e.unit_single k).symm (e.unit_single k).symm)⟩,
      (w.length + 2) * (∑ _ : S.ι, c + 1), fun i => ⟨_, ?_, fun _ c => dies i k x y _ (add_mem c ((outer.pair slow).cone i))⟩⟩
    rw [mul_assoc, add_one_mul, sum_mul]; gcongr; exacts [ge .., (H.prime i).pos]) fun z h => diagonal_le fun k a b => by
      simpa only [minor_eq, map_sub, map_mul, Embedded.change_system] using h _ ⟨k, a, b, rfl⟩
  refine ⟨ClassSpace.twist (-e'.unit fun _ => t) x, fun ℓ j => sub_eq_zero.1 ?_⟩
  have large (j : S.ι → ℕ) : ℓ (H.cl Z fun i => ((jetsOf X (u i) a (d :: w)).obj ((E i).twist (p i • e.unit (j + fun _ => t)))).twist (o i)) = ℓ (ClassSpace.twist (e'.unit j) x) := by
    have bigger := (big.twist (outer.pair slow)).twist (slow_prime (Sum.elim (0 : S.ι → ℕ) j))
    refine .trans (by simp only [g, e.unit_plus, smul_add, add_assoc, sub_add_cancel]) <| (val _ (sums ℓ) _ ((slow_prime j).add slow)).trans <| congrArg ℓ <|
      ((H.sums Z).iso ((big.twist (slow_zero.pair ((slow_prime j).add slow))).fst.twist outer) bigger.fst fun i => by
        refine .trans ?_ ((X.fst X).pushFunctor.mapIso (X := ((N i).twist (0, p i • e.unit j + g i)).twist ((X.fst X).deg (o i))) (Mod.isoOf _ _ (.refl _ _) fun d _ m => ?_))
        · first | exact (X.fst X).pushTwist _ _ | exact ((X.fst X).pushTwist _ _).symm
        · exact (N i).mem_of_eq m
            (Prod.ext (show d.1 + o i + 0 = d.1 + p i • e.unit 0 + o i by simp) (show d.2 + 0 + (p i • e.unit j + g i) = d.2 + p i • e.unit j + g i by abel))).trans ?_
    rw [H.cl_fst Z bigger, H.cl_twist, diag, ← ClassSpace.push_twist, ClassSpace.push_push]
    simp only [Map.fst_pair, ClassSpace.push_id]
    exact congrArg (ClassSpace.twist · x) (add_eq_right.2 e'.unit_nought)
  have sums := (sums ℓ).jets s R.1 l
  have poly := sums.poly (h := (p · • 1)) (b.twist (slow_prime j)) (by simpa only [e.unit_times] using slow_prime 1)
  have tw (n : ℕ) := sums.iso ((b.twist (slow_prime j)).twist ((slow_prime 1).smul n)) (b.twist (slow_prime (j + n • 1))) fun i =>
    Mod.isoOf _ _ (.refl _ _) fun _ _ m => (E i).mem_of_eq m (by rw [e.unit_plus, e.unit_times]; module)
  simp only [e.unit_times, tw] at poly
  have := eq_of_eventually poly (poly_twist ℓ (ClassSpace.twist (e'.unit j) (ClassSpace.twist (-e'.unit fun _ => t) x)) (e'.unit 1)) <| (eventually_ge_atTop t).mono fun n l => by
    have z : (j + (n - t) • 1 + fun _ => t) = j + n • 1 := by ext; simp; omega
    rw [← z, large, ClassSpace.twist_twist, ClassSpace.twist_twist, eq_sub_of_add_eq ((e'.unit_plus ..).symm.trans (congrArg _ z)), e'.unit_plus, e'.unit_times]
    congr 3; abel
  simpa [sub_eq_zero, -ClassSpace.twist_twist] using this

end Action.HasLargeCharacteristic
end GaussianVarieties.Fibre
