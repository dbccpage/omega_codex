import Gln.GaussianModel.Varieties.Fibre.Generic.AlgebraicExtension
import Gln.GaussianModel.Varieties.Contraction.CompositeProblem

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Fibre.Generic
open RamanujanBound RamanujanBound.Variety TensorProduct Module Finset Contract Function
open Jets (evalSnd evalFst)

section
variable {X X' C : Variety Qbar} {M N ι : Type} [AddCommGroup M] [Module Qbar M] [AddCommGroup N] [Module Qbar N] [Fintype ι]

variable (X C X')

abbrev four := (X.prod C).prod (C.prod X')
abbrev ends : Map (four X X' C) (X.prod X') := (X.fst C).prodMap (C.snd X')
abbrev mid : Map (four X X' C) (C.prod C) := (X.snd C).prodMap (C.fst X')

def regroup : (four X X' C).A ≃ₗ[Qbar] (X.prod X').A ⊗[Qbar] (C.prod C).A := (TensorProduct.comm Qbar C.A X'.A).lTensor _ ≪≫ₗ tensorTensorTensorComm Qbar X.A C.A X'.A C.A

variable {X C X'}

theorem prodMap_tmul {Y Y' : Variety Qbar} (f : Map Y X) (g : Map Y' X') [f.Linear] [g.Linear] (a b) : (f.prodMap g).ring (a ⊗ₜ b) = f.ring a ⊗ₜ g.ring b :=
  (Algebra.TensorProduct.tmul_mul_tmul (f.ring a) 1 1 (g.ring b)).trans (by simp)

theorem regroup_symm (y z) : (regroup X X' C).symm (y ⊗ₜ z) = (ends X X' C).ring y * (mid X X' C).ring z := by
  refine TensorProduct.inductionOn y (fun a a' => ?_) fun _ _ a b => ?_
  refine TensorProduct.inductionOn z (fun b b' => ?_) fun _ _ a b => ?_
  · rw [prodMap_tmul, prodMap_tmul]
    change (a ⊗ₜ b) ⊗ₜ (b' ⊗ₜ a') = ((a ⊗ₜ 1) ⊗ₜ (1 ⊗ₜ a') * (1 ⊗ₜ b) ⊗ₜ (b' ⊗ₜ 1) : (X.A ⊗[Qbar] C.A) ⊗[Qbar] (C.A ⊗[Qbar] X'.A)); simp
  all_goals simp only [tmul_add, add_tmul, map_add, mul_add, add_mul, a, b]

@[elab_as_elim] theorem four_induction {P : (four X X' C).A → Prop} (x) (pure : ∀ y z, P ((ends X X' C).ring y * (mid X X' C).ring z)) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  (regroup X X' C).symm.surjective.forall.2 (fun x => x.inductionOn (by simpa only [regroup_symm]) fun _ _ => by rw [map_add]; apply add) x

def middle (φ : Dual Qbar (C.prod C).A) : (four X X' C).A →ₗ[Qbar] (X.prod X').A := evalSnd (X := X.prod X') φ ∘ₗ (regroup X X' C).toLinearMap

theorem middle_pure (φ y z) : middle φ ((ends X X' C).ring y * (mid X X' C).ring z) = φ z • y := congrArg (evalSnd φ) ((regroup X X' C).symm_apply_eq.1 (regroup_symm y z)).symm

theorem middle_mul (φ y z x) : middle φ ((ends X X' C).ring y * (mid X X' C).ring z * x) = y * middle (φ ∘ₗ .mulLeft Qbar z) x :=
  four_induction x (fun _ _ => by rw [mul_mul_mul_comm, ← map_mul, ← map_mul, middle_pure, middle_pure, mul_smul_comm]; rfl) fun _ _ a b => by simp only [mul_add, map_add, a, b]

def both (φ ψ : Dual Qbar C.A) : Dual Qbar (C.prod C).A := dualDistrib Qbar _ _ (φ ⊗ₜ ψ)

@[simp] theorem both_tmul (φ ψ) (a b : C.A) : both φ ψ (a ⊗ₜ b) = φ a * ψ b := rfl

theorem eq_zero_of_forms {J : Type} {φ : J → Dual Qbar X'.A} (sep : ∀ a, (∀ j, φ j a = 0) → a = 0) {z : (X.prod X').A} (h : ∀ j, evalSnd (φ j) z = 0) : z = 0 := by
  refine (Submodule.baseChange_bot (A := X.A)).le (Marked.mem_baseChange.2 fun l => sep _ fun j => .trans ?_ ((congrArg l (h j)).trans (map_zero l)))
  exact TensorProduct.inductionOn z (fun a b => (map_smul (φ j) (l a) b).trans ((mul_comm ..).trans (map_smul l (φ j b) a).symm)) fun _ _ a b => by simp only [map_add, a, b]

theorem exists_forms (I : Submodule Qbar M) (b : ι → M) : ∃ (n : ℕ) (φ : Fin n → Dual Qbar M) (e : Fin n → M), (∀ k, I ≤ (φ k).ker) ∧ ∀ p, b p - ∑ k, φ k (b p) • e k ∈ I := by
  let V := Submodule.span Qbar (.range (I.mkQ ∘ b))
  have : Module.Finite Qbar V := .span_of_finite _ (Set.finite_range _)
  choose φ h using fun k => ((finBasis Qbar V).coord k).exists_extend
  choose e k using fun k => I.mkQ_surjective (finBasis Qbar V k)
  refine ⟨_, (φ · ∘ₗ I.mkQ), e, fun _ => I.ker_mkQ.ge.trans (LinearMap.ker_le_ker_comp ..), fun p => I.ker_mkQ.le ?_⟩
  have := congrArg V.subtype ((finBasis Qbar V).sum_repr ⟨_, Submodule.subset_span ⟨p, rfl⟩⟩)
  simp only [← Basis.coord_apply, ← h, map_sum, map_smul] at this
  simp only [LinearMap.mem_ker, map_sub, map_sum, map_smul, k]; exact sub_eq_zero.2 this.symm

theorem sum_mem_iff {κ : Type} [Fintype κ] (I : Ideal (X.prod X').A) (J K : Ideal C.A) (a : ι → C.A) (b : κ → C.A) (f : ι × κ → _) :
    ∑ p, (ends X X' C).ring (f p) * (mid X X' C).ring (a p.1 ⊗ₜ b p.2) ∈ I.map (ends X X' C).ring ⊔ (J.map (C.fst C).ring ⊔ K.map (C.snd C).ring).map (mid X X' C).ring ↔
      ∀ φ ψ : Dual Qbar C.A, (∀ x ∈ J, φ x = 0) → (∀ x ∈ K, ψ x = 0) → ∑ p, (φ (a p.1) * ψ (b p.2)) • f p ∈ I := by
  refine ⟨fun m φ ψ j k => ?_, fun h => ?_⟩
  · let L := J.map (C.fst C).ring ⊔ K.map (C.snd C).ring
    let P : Ideal (four X X' C).A := ⟨⟨⟨{x | ∀ χ : Dual Qbar (C.prod C).A, (∀ z ∈ L, χ z = 0) → middle χ x ∈ I}, fun a b χ z => (map_add (middle χ) ..).symm ▸ add_mem (a χ z) (b χ z)⟩, by simp⟩,
      fun r x h χ o => four_induction r (fun y z => Set.mem_of_eq_of_mem (middle_mul ..) (I.mul_mem_left _ (h _ fun _ m => o _ (L.mul_mem_left z m))))
        fun _ _ a b => by rw [add_smul, map_add]; exact add_mem a b⟩
    refine Set.mem_of_eq_of_mem (by simp only [map_sum, middle_pure]; rfl) (sup_le (c := P) (Ideal.map_le_iff_le_comap.2 fun y m χ _ => ?_)
      (Ideal.map_le_iff_le_comap.2 fun z m χ o => ?_) m (both φ ψ) fun z m => ?_)
    · rw [← mul_one ((ends ..).ring y), ← map_one (mid X X' C).ring, middle_pure]; exact I.smul_of_tower_mem _ m
    · rw [← one_mul ((mid ..).ring z), ← map_one (ends X X' C).ring, middle_pure, o z m, zero_smul]; exact zero_mem _
    obtain ⟨_, u, _, v, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro ((Ideal.map_includeLeft_eq (R := Qbar) J).le u) ((Ideal.map_includeRight_eq (R := Qbar) K).le v)
    rw [map_add, ← add_zero 0]
    exact congrArg₂ _ (x.inductionOn (fun a b => (both_tmul φ ψ a b).trans (by simp [j a a.2])) (by simp +contextual))
      (y.inductionOn (fun b a => (both_tmul φ ψ b a).trans (by simp [k a a.2])) (by simp +contextual))
  obtain ⟨⟨_, φ, u, j, p⟩, _, ψ, v, k, q⟩ := And.intro (exists_forms (J.restrictScalars Qbar) a) (exists_forms (K.restrictScalars Qbar) b)
  suffices ∀ {B : Type} [CommRing B] [Algebra Qbar B] (o : (X.prod X').A →ₐ[Qbar] B) (l r : C.A →ₐ[Qbar] B), (∀ x ∈ I, o x = 0) → (∀ x ∈ J, l x = 0) → (∀ x ∈ K, r x = 0) →
      ∑ p, o (f p) * (l (a p.1) * r (b p.2)) = 0 by
    let π := Ideal.Quotient.mkₐ Qbar (I.map (ends X X' C).ring ⊔ (J.map (C.fst C).ring ⊔ K.map (C.snd C).ring).map (mid X X' C).ring)
    refine Ideal.Quotient.eq_zero_iff_mem.1 <| (map_sum ..).trans <| .trans (sum_congr rfl fun p _ => ?_) <| this (π.comp (ends ..).alg) (π.comp ((mid ..).alg.comp (C.fst C).alg))
      (π.comp ((mid ..).alg.comp (C.snd C).alg)) ?_ ?_ ?_
    · rw [show a p.1 ⊗ₜ b p.2 = (C.fst C).ring (a p.1) * (C.snd C).ring (b p.2) from (prodMap_tmul (.id C) (.id C) ..).symm, map_mul (mid ..).ring]; rfl
    all_goals refine fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 ?_
    exacts [Ideal.mem_sup_left (Ideal.mem_map_of_mem _ m), Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ m))),
      Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ m)))]
  intro B _ _ o l r x y z
  refine .trans ?_ (sum_eq_zero (s := univ) fun (t : _ × _) _ => mul_eq_zero_of_left (x _ (h _ _ (j t.1) (k t.2))) (l (u t.1) * r (v t.2)))
  simp only [fun i => sub_eq_zero.1 ((map_sub ..).symm.trans (y _ (p i))), fun i => sub_eq_zero.1 ((map_sub ..).symm.trans (z _ (q i))), map_sum, map_smul, sum_mul_sum, ← sum_product']
  simp only [mul_sum, sum_mul, smul_mul_smul, smul_mul_assoc, mul_smul_comm, smul_smul]; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by module

end

variable {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {T : Blocks} {Z : Variety A} {X X' C : Variety Qbar} [e : Embedded Z T] [e' : Embedded C T]

variable (Z C) in
def barEquiv : Qbar ⊗[A] Z.A ≃ₐ[Qbar] C.A := (exists_barEquiv Z C).choose

omit [IsDomain A] [IsPrincipalIdealRing A] in
theorem barEquiv_tmul (c a) : barEquiv Z C (c ⊗ₜ a) = c • (e.change e').ring a := (exists_barEquiv Z C).choose_spec.2 c a

variable (C) in
def extendForm (l : Dual A Z.A) : Dual Qbar C.A := l.baseChange Qbar ∘ₗ (barEquiv Z C).symm.toLinearMap

omit [IsDomain A] [IsPrincipalIdealRing A] in
@[simp] theorem extendForm_change (l a) : extendForm C l ((e.change e').ring a) = algebraMap A Qbar (l a) := by
  rw [← one_smul Qbar ((e.change e').ring a), ← barEquiv_tmul]; simp [extendForm, Algebra.algebraMap_eq_smul_one]

omit [IsDomain A] [IsPrincipalIdealRing A] in
theorem sum_extendForm {ι : Type} [Fintype ι] {g} (b : Basis ι A (Z.deg g)) (x) : ∑ p, extendForm C (Jets.coord b p) x • (e.change e').ring (b p) = C.O.proj ((e.change e').deg g) x := by
  obtain ⟨x, rfl⟩ := (barEquiv Z C).surjective x
  refine x.inductionOn (fun c a => Mod.induction Z.O (P := fun a : Z.A => ∑ p, extendForm C (Jets.coord b p) (barEquiv Z C (c ⊗ₜ a)) • (e.change e').ring (b p) =
    C.O.proj ((e.change e').deg g) (barEquiv Z C (c ⊗ₜ a)))
    (fun h a m => ?_) (fun _ _ a b => by simp only [tmul_add, map_add, add_smul, sum_add_distrib, a, b]) a) fun _ _ a b => by simp only [map_add, add_smul, sum_add_distrib, a, b]
  simp only [barEquiv_tmul, map_smul, extendForm_change, smul_assoc, ← smul_sum]; congr 1
  obtain rfl | n := eq_or_ne h g
  · rw [C.O.proj_of_mem ((e.change e').map_mem m)]; simpa [Algebra.smul_def, Map.Linear.commutes] using congr((e.change e').ring $(Jets.sum_coord b m))
  · rw [C.O.proj_of_ne ((e.change e').map_mem m) ((extension C Z.O).injective.ne n)]
    exact sum_eq_zero fun p _ => by rw [show Jets.coord b p a = 0 from (congrArg (b.coord p) (Subtype.ext (Z.O.proj_of_ne m n))).trans (map_zero _)]; simp

omit [IsDomain A] [IsPrincipalIdealRing A] in
variable (Z C) in
abbrev change₂ : Map (C.prod C) (Z.prod Z) := Embedded.change .prod .prod

omit [IsDomain A] [IsPrincipalIdealRing A] in
theorem change_tmul (a b : Z.A) : (change₂ Z C).ring (a ⊗ₜ b) = (e.change e').ring a ⊗ₜ (e.change e').ring b := by
  have (p : Map (Z.prod Z) Z) (q : Map (C.prod C) C) [p.Linear] [q.Linear] (h : ∀ v, (change₂ Z C).ring (p.ring (e.reduce (.X v))) = q.ring (e'.reduce (.X v))) (a) :
      (change₂ Z C).ring (p.ring a) = q.ring ((e.change e').ring a) := by
    obtain ⟨a, rfl⟩ := e.surjective a
    rw [e.change_reduce]
    induction a using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.map_C]; simp only [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Map.Linear.commutes]; rfl
    | _ => simp only [map_add, map_mul, MvPolynomial.map_X, *]
  have sys {A : Type} [CommRing A] (X : Variety A) [e : Embedded X T] (v : T.Var) : (X.fst X).ring (e.reduce (.X v)) = Embedded.reduce (S := T.prod T) (.X ⟨.inl v.1, v.2⟩) ∧
      (X.snd X).ring (e.reduce (.X v)) = Embedded.reduce (S := T.prod T) (.X ⟨.inr v.1, v.2⟩) := ⟨.symm (MvPolynomial.aeval_X ..), .symm (MvPolynomial.aeval_X ..)⟩
  rw [show a ⊗ₜ b = (Z.fst Z).ring a * (Z.snd Z).ring b from ((Algebra.TensorProduct.tmul_mul_tmul a 1 1 b).trans (by simp)).symm, map_mul,
    this _ (C.fst C) fun v => by rw [(sys Z v).1, (sys C v).1, Embedded.change_reduce, MvPolynomial.map_X],
    this _ (C.snd C) fun v => by rw [(sys Z v).2, (sys C v).2, Embedded.change_reduce, MvPolynomial.map_X]]
  exact (Algebra.TensorProduct.tmul_mul_tmul _ 1 1 _).trans (by simp)

variable [Jets.Base Z] {d d' : ℕ}

theorem sum_eq_zero_iff {ι : Type} [Fintype ι] (f : ι → _) (z : ι → (Z.prod Z).A) : ∑ r, (ends X X' C).ring (f r) * (mid X X' C).ring ((change₂ Z C).ring (z r)) = 0 ↔
    ∀ l l', ∑ r, algebraMap A Qbar (dualDistrib A Z.A Z.A (l ⊗ₜ l') (z r)) • f r = 0 := by
  have sep (a : C.A) (h : ∀ l : Dual A Z.A, extendForm C l a = 0) : a = 0 := by
    classical
    have (M : C.Mod) (m : M) (h : ∀ g, M.proj g m = 0) : m = 0 := (DirectSum.sum_support_decompose M.deg m).symm.trans (sum_eq_zero fun g _ => (M.proj_apply m).symm.trans (h g))
    exact this C.O a <| e'.degree.surjective.forall.2 fun g => by rw [← e.change_degree e', ← sum_extendForm (finBasis A _)]; simp [h]
  let φ (l : _ × _) : Dual Qbar (C.prod C).A := both (extendForm C (Z := Z) l.1) (extendForm C (Z := Z) l.2)
  have (l l' : Dual A Z.A) (z) : algebraMap A Qbar (dualDistrib A Z.A Z.A (l ⊗ₜ l') z) = φ (l, l') ((change₂ Z C).ring z) :=
    z.inductionOn (fun a b => by rw [change_tmul]; simp [φ]) fun _ _ a b => by simp only [map_add, a, b]
  simp only [this, ← middle_pure (X := X) (X' := X'), ← map_sum]
  refine ⟨fun h => by simp only [h, map_zero, implies_true], fun h => (regroup X X' C).map_eq_zero_iff.1 (eq_zero_of_forms (X := X.prod X') (φ := φ) (fun z h => ?_) fun l => h ..)⟩
  exact eq_zero_of_forms sep fun l' => sep _ fun l => .trans (TensorProduct.inductionOn (motive := fun z => extendForm C l (evalSnd (X := C) (extendForm C l') z) = φ (l, l') z) z
    (fun a b => (map_smul (extendForm C l) (extendForm C l' b) a).trans (mul_comm ..))
    fun _ _ a b => by simp only [map_add, a, b]) (h (l, l'))

variable (C) in
def vector (p : Index Z 1 d × Index Z 1 d') : (C.prod C).A := (e.change e').ring (basis Z 1 d p.1) ⊗ₜ (e.change e').ring (basis Z 1 d' p.2)

variable (C) in
def covector (p : Index Z 1 d × Index Z 1 d') : Dual Qbar (C.prod C).A := both (extendForm C (Jets.coord (basis Z 1 d) p.1)) (extendForm C (Jets.coord (basis Z 1 d') p.2))

variable (C) in
def glue (f : Index Z 1 d × Index Z 1 d' → (X.prod X').A) : (four X X' C).A := ∑ p, (ends X X' C).ring (f p) * (mid X X' C).ring (vector C p)

@[simp] theorem middle_glue (f : Index Z 1 d × Index Z 1 d' → (X.prod X').A) (p) : middle (covector C p) (glue C f) = f p := by
  simp only [glue, map_sum, middle_pure]; simp [covector, vector, Jets.coord_self, Fintype.sum_prod_type]

variable (C d d') in
abbrev degree₄ (g : (X.prod X').G) : (four X X' C).G := ((g.1, d • e'.unit 1), d' • e'.unit 1, g.2)

theorem glue_mem {f : Index Z 1 d × Index Z 1 d' → _} {g} (h : ∀ p, f p ∈ (X.prod X').deg g) : glue C f ∈ (four X X' C).deg (degree₄ C d d' g) := sum_mem fun p _ =>
  Variety.mul_mem _ ((ends X X' C).map_mem (h p)) ((mid X X' C).map_mem (g := (_, _)) (Submodule.apply_mem_map₂ _ ((e.change e').map_mem (basis Z 1 d p.1).2)
    ((e.change e').map_mem (basis Z 1 d' p.2).2))) (show (((g.1, 0), 0) + (0, 0, g.2) + (((0, _), 0) + (0, _, 0)) : (X.G × C.G) × C.G × X'.G) = ((_, _), _, _) by simp)

theorem exists_glue {g x} (h : x ∈ (four X X' C).deg (degree₄ C d d' g)) : ∃ f : Index Z 1 d × Index Z 1 d' → _, (∀ p, f p ∈ (X.prod X').deg g) ∧ glue C f = x := by
  let G := ∑ p : Index Z 1 d × Index Z 1 d', LinearMap.mulRight Qbar ((mid X X' C).ring (vector C p)) ∘ₗ (ends X X' C).alg.toLinearMap ∘ₗ .proj p
  have k (f) : G f = glue C f := LinearMap.sum_apply ..
  suffices (four X X' C).deg (degree₄ C d d' g) ≤ .map G (.pi .univ fun _ => (X.prod X').deg g) from (this h).imp fun f h => ⟨(h.1 · trivial), k f ▸ h.2⟩
  change Submodule.map₂ _ (.map₂ ..) (.map₂ ..) ≤ _
  rw [Submodule.map₂_eq_span_image2 _ (X.deg _), Submodule.map₂_eq_span_image2 _ (C.deg _), Submodule.map₂_span_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, _, ⟨b', hb', a', ha', rfl⟩, rfl⟩
  have (d : ℕ) (b) (m : b ∈ C.deg (d • e'.unit 1)) := (sum_extendForm (basis Z 1 d) b).trans (C.O.proj_of_mem (by simpa using m))
  refine ⟨(covector C · (b ⊗ₜ b') • a ⊗ₜ a'), fun _ _ => Submodule.smul_mem _ _ (Submodule.apply_mem_map₂ _ ha ha'), ?_⟩
  simp only [k, glue, ← regroup_symm, ← map_sum, smul_tmul, ← tmul_sum]
  refine congrArg (fun z => (regroup X X' C).symm ((a ⊗ₜ a') ⊗ₜ z)) (.trans ?_ congr($(this d b hb) ⊗ₜ[Qbar] $(this d' b' hb')))
  rw [sum_tmul, Fintype.sum_prod_type]; simp only [tmul_sum, smul_tmul_smul]; rfl

theorem mem_killers {m k} : k ∈ annihilatingForms₃ Z m d ↔ ∃ φ : Dual Qbar C.A, (∀ f ∈ (m.ideal 1).map e'.reduce, φ f = 0) ∧ (fun p => φ ((e.change e').ring (basis Z 1 d p))) = k := by
  rw [show (m.ideal 1).map e'.reduce = ((m.ideal 1).map e.bar).map (barEquiv Z C) from
    (congrArg (Ideal.map · _) (AlgHom.ext (exists_barEquiv Z C).choose_spec.1).symm).trans (Ideal.map_mapₐ e.bar (barEquiv Z C).toAlgHom).symm]
  exact (barEquiv Z C).toLinearEquiv.dualMap.surjective.exists.trans (by simp [Ideal.mem_map_of_equiv, barEquiv_tmul, funext_iff, eq_comm (a := k _)])

end GaussianVarieties.Fibre.Generic
