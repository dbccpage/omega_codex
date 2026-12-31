import Gln.GaussianModel.Ramanujan.Pairing.TorAcyclic
import Gln.GaussianModel.Ramanujan.Pairing.ColourAction
import Gln.GaussianModel.Ramanujan.Variety.Smooth.VectorBundle

noncomputable section
namespace RamanujanBound.Axes.Base
open CategoryTheory Limits Function TensorProduct Pairing Variety

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {k : Type} [Field k] {X : Variety k} [Algebra X.A B] (β : 𝔸.Base X) {Z : Set X.Point} {N : ℕ} {U V W : X.Mod}

variable (R) in
abbrev timesComplex (V : X.Mod) : GradedComplex 𝒜 R ⥤ GradedComplex 𝒜 R := (β.times R V).mapHomologicalComplex _

abbrev timesShortComplex (P : GradedComplex 𝒜 R) {u : U ⟶ V} {v : V ⟶ W} (h : ∀ m, v (u m) = 0) : ShortComplex (GradedComplex 𝒜 R) :=
  .mk (((β.timesMap R u).mapHomologicalComplex _).app P) (((β.timesMap R v).mapHomologicalComplex _).app P)
    (HomologicalComplex.hom_ext _ _ fun n => (β.timesShort (P.X n) h).zero)

theorem _root_.RamanujanBound.Pairing.exists_natTrans {F F' : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜 (ModuleCat.{0} R)} (a b : G)
    (φ : ∀ M, Tot (F.obj M) →ₗ[R] Tot (F'.obj M)) (smul : ∀ M (x : B) t, φ M (x • t) = x • φ M t)
    (map : ∀ {M N} (f : M ⟶ N) t, φ N (Tot.map (F.map f) t) = Tot.map (F'.map f) (φ M t))
    (mem : ∀ M g m, φ M (Tot.of _ (g + a) m) ∈ (Tot.of _ (g + b)).range) :
    ∃ η : F ⋙ GrMod.twistF 𝒜 _ a ⟶ F' ⋙ GrMod.twistF 𝒜 _ b, ∀ M g m, Tot.of (F'.obj M) (g + b) ((η.app M).app g m) = φ M (Tot.of _ (g + a) m) := by
  obtain ⟨f, e⟩ : ∃ f : ∀ M g, (F.obj M).obj (g + a) ⟶ (F'.obj M).obj (g + b), ∀ M g m, Tot.of _ _ (f M g m) = φ M (Tot.of _ _ m) :=
    ⟨fun M g => ModuleCat.ofHom (Tot.part _ _ ∘ₗ φ M ∘ₗ Tot.of _ _), fun M g m => let ⟨_, e⟩ := mem M g m; by simp [← e]⟩
  have comm M g h x (hx : x ∈ 𝒜 (h - g)) : (F.obj M).act (g + a) _ x ≫ f M h = f M g ≫ (F'.obj M).act _ _ x :=
    ConcreteCategory.hom_ext _ _ fun m => Tot.of_injective _ _ <| by
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, e, Tot.of_act _ (by simpa), Tot.of_act _ (by simpa), smul, e]
  have nat {M N} (u : M ⟶ N) g : (F.map u).app _ ≫ f N g = f M g ≫ (F'.map u).app _ :=
    ConcreteCategory.hom_ext _ _ fun m => Tot.of_injective _ _ <| by
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, e, ← Tot.map_of, ← Tot.map_of, map, e]
  exact ⟨⟨fun M => GrMod.homMk (f M) (comm M), fun _ _ u => GrMod.hom_ext (nat u)⟩, e⟩

theorem kills_times {J : Ideal X.A} (h : ∀ a ∈ J, ∀ v : V, a • v = 0) (M) : Kills J ((β.times R V).obj M) := fun a m t => (β.el M V).injective <| by
  rw [← algebraMap_smul B, elementMap_smul, algebraMap_smul, map_zero]
  induction β.el M V t with
  | add _ _ a b => simp [a, b]
  | tmul t v => rw [← tmul_smul, h a m, tmul_zero]

variable [BigLength R]

theorem short {M} (a : 𝔸.acyclic R Z N M) {u : U ⟶ V} {v : V ⟶ W} (i : Injective u) (e : Exact u v) (s : Surjective v) (t : Pairing.Tame U Z N)
    (w : X.FlatOn Zᶜ W) : 𝔸.Short (β.timesShort M e.apply_apply_eq_zero) where
  left := negligible_of_torsion <| torsion_kernel (f := (β.timesMap R u).app M) fun z h l =>
    (a u v i e s t w (β.el M U z) (by rw [← β.el_timesMap_eq_lTensor u, h, map_zero]) l).imp fun _ h => (β.el M U).injective (by simpa)
  middle := ObjectProperty.prop_of_isZero _ ((ShortComplex.exact_iff_isZero_homology _).1 (β.exact_timesShort M e s))
  right := have := β.epi_timesMap M s; ObjectProperty.prop_of_isZero _ (isZero_cokernel_of_epi _)

def _root_.RamanujanBound.Pairing.Small {K K' : GradedComplex (spaceDeg r) R} (f : K ⟶ K') (δ : ENNReal) : Prop :=
  ∃ (L : GradedComplex (spaceDeg r) R) (u : K ⟶ L) (v : L ⟶ K'), u ≫ v = f ∧ esize (((space r).Q R).obj L) ≤ δ

section
variable {K K' K'' : GradedComplex (spaceDeg r) R} {f g : K ⟶ K'} {δ ε : ENNReal}

private theorem esize_biprod (K K' : GradedComplex (spaceDeg r) R) :
    esize (((space r).Q R).obj (K ⊞ K')) ≤ esize (((space r).Q R).obj K) + esize (((space r).Q R).obj K') :=
  esize_le_add ((space r).isTri_Q (ShortComplex.Splitting.ofHasBinaryBiproduct K K').shortExact).isExt

private theorem small_zero : Pairing.Small (0 : K ⟶ K') δ :=
  ⟨_, 0, 0, zero_comp, (esize_eq_zero.2 (((space r).Q R).map_isZero (isZero_zero _))).trans_le zero_le⟩

private theorem small_add : Pairing.Small f δ → Pairing.Small g ε → Pairing.Small (f + g) (δ + ε) := fun ⟨_, u, v, e, a⟩ ⟨_, u', v', e', b⟩ =>
  ⟨_, biprod.lift u u', biprod.desc v v', by simp [e, e'], (esize_biprod ..).trans (add_le_add a b)⟩

private theorem exists_common {ι : Type} {f : ι → (K ⟶ K')} {δ : ι → ENNReal} (h : ∀ i, Pairing.Small (f i) (δ i)) (s : Finset ι) :
    ∃ L : GradedComplex (spaceDeg r) R, esize (((space r).Q R).obj L) ≤ ∑ i ∈ s, δ i ∧ ∀ i ∈ s, ∃ (u : K ⟶ L) (v : L ⟶ K'), u ≫ v = f i := by
  induction s using Finset.cons_induction with
  | empty => exact let ⟨L, _, _, _, l⟩ := small_zero (K := K) (K' := K) (δ := 0); ⟨L, l, by simp⟩
  | cons i s _ ih =>
    obtain ⟨L, a, ih⟩ := ih
    obtain ⟨L', u, v, e, b⟩ := h i
    refine ⟨L' ⊞ L, by grw [esize_biprod, a, b, Finset.sum_cons], (Finset.forall_mem_cons ..).2 ⟨⟨u ≫ biprod.inl, biprod.fst ≫ v, by simpa⟩, fun j m => ?_⟩⟩
    exact let ⟨u, v, e⟩ := ih j m; ⟨u ≫ biprod.inr, biprod.snd ≫ v, by simpa⟩

end

variable (𝔸 R) in
def _root_.RamanujanBound.Axes.mulOver (y : B) (a b : G) : GrMod.twistF 𝒜 _ a ⋙ 𝔸.toSpace.res R ⟶ GrMod.twistF 𝒜 _ b ⋙ 𝔸.toSpace.res R where
  app M := 𝔸.homOver (M := M.twist a) (N := M.twist b) (fun g => M.act (g + a) (g + b) y) fun _ _ x h z =>
    (M.act_comp (by rwa [add_sub_add_right_eq_sub]) ..).trans <| (congrArg _ (z y)).trans (M.act_comp' (y := x) (by rwa [add_sub_add_right_eq_sub]) ..).symm
  naturality _ _ f := GrMod.hom_ext fun n => (f.comm (𝔸.toSpace.deg n + a) (𝔸.toSpace.deg n + b) y).symm

omit [BigLength R] in
private theorem exists_factor (K : GradedComplex 𝒜 R) {L : GradedComplex (spaceDeg r) R} {n : ℕ} {i} (u : _ ⟶ L) (v)
    (e : u ≫ v = ((𝔸.mulOver R (𝔸.x i ^ n) 0 (n • 𝔸.h)).mapHomologicalComplex _).app K) :
    letI K' := ((GrMod.twistF 𝒜 _ 0 ⋙ 𝔸.toSpace.res R).mapHomologicalComplex _).obj K
    ∃ (u : Unit → (K' ⟶ (twistComplex _ R 0).obj L)) (v : Unit → (_ ⟶ (twistComplex _ R (n • (space r).h)).obj K')),
      ∀ j a, ∑ l, ((u l).f j).app a ≫ ((v l).f j).app a = (K'.X j).act a (a + n • (space r).h) ((space r).x i ^ n) := by
  have d a : 𝔸.toSpace.deg a + n • 𝔸.h = 𝔸.toSpace.deg (a + n • (space r).h) + 0 := by rw [add_zero, map_add, map_nsmul, 𝔸.toSpace.deg_h]
  let c : GrMod.twistF 𝒜 _ (n • 𝔸.h) ⋙ 𝔸.toSpace.res R ⟶ (GrMod.twistF 𝒜 _ 0 ⋙ 𝔸.toSpace.res R) ⋙ GrMod.twistF _ _ (n • (space r).h) :=
    ⟨fun M => GrMod.homMk (fun a => M.act _ _ 1) fun a b x hx => ((𝔸.res_act (M.twist _) hx =≫ _).trans (act_comp_one M (d b) _)).trans <|
      ((_ ≫= 𝔸.res_act (M.twist 0) (a := a + n • (space r).h) (by rwa [add_sub_add_right_eq_sub])).trans (one_comp_act M (d a) _)).symm,
      fun _ _ f => GrMod.hom_ext fun _ => (f.comm ..).symm⟩
  let z : (twistComplex _ R 0).obj L ≅ L := (NatIso.mapHomologicalComplex (twistZeroF _ _) _).app L
  refine ⟨fun _ => u ≫ z.inv, fun _ => z.hom ≫ v ≫ (c.mapHomologicalComplex _).app K, fun j a => (Fintype.sum_unique _).trans ?_⟩
  have w : (u ≫ z.inv) ≫ z.hom ≫ v ≫ (c.mapHomologicalComplex _).app K = (u ≫ v) ≫ (c.mapHomologicalComplex _).app K := by simp
  rw [e] at w
  refine (GrMod.congr_app (HomologicalComplex.congr_hom w j) a).trans <| (act_comp_one (K.X j) (d a) _).trans <|
    .trans ?_ (𝔸.res_act ((K.X j).twist 0) (by simpa using SetLike.pow_mem_graded n ((space r).mem i))).symm
  rw [𝔸.toSpace.ring.map_pow, 𝔸.toSpace.ring_x]

omit [BigLength R] in
theorem exists_through {b c : X.G} {w : V} {φ} (hw : w ∈ V.deg b) (hφ : φ ∈ V.homDeg X.O (c - b)) :
    ∃ (u : β.times R V ⋙ GrMod.twistF 𝒜 _ 0 ⟶ GrMod.twistF 𝒜 _ (β.deg (c - b))) (v : _ ⟶ β.times R V ⋙ GrMod.twistF 𝒜 _ (β.deg c)), ∀ M a m,
      β.el M V (Tot.of _ (a + β.deg c) (((u ≫ v).app M).app a m)) = (φ.smulRight w).lTensor _ (β.el M V (Tot.of _ (a + 0) m)) := by
  let f (M : GrMod 𝒜 (ModuleCat.{0} R)) := (TensorProduct.rid X.A (Tot M)).toLinearMap ∘ₗ φ.lTensor (Tot M)
  have op M (x : R) t : f M (x • t) = x • f M t := by induction t <;> simp_all [f, smul_tmul', smul_comm _ x]
  have smul M (x : B) t : f M (x • t) = x • f M t := by induction t <;> simp_all [f, smul_tmul', smul_comm _ x]
  obtain ⟨u, hu⟩ := exists_natTrans (F := β.times R V) (F' := 𝟭 _) 0 (β.deg (c - b)) (fun M => { f M with map_smul' := op M } ∘ₗ (β.el M V).toLinearMap)
    (fun M x t => (congrArg (f M) (β.elementMap_smul x t)).trans (smul ..))
    (fun {M N} g t => show f N (β.el N V _) = Tot.map g (f M (β.el M V t)) by
      rw [elementMap_map]; induction β.el M V t with
      | add _ _ a b => simp only [map_add, a, b]
      | tmul t v => exact ((lin X g).map_smul ..).symm)
    fun M g m => β.graded_induction (P := fun t => f M t ∈ (Tot.of M _).range) (β.el_of_mem_deg m)
      (fun a m d v hv e => Tot.smul_mem (β.mem (hφ d v hv)) ⟨m, rfl⟩ (by rw [map_add]; grind)) fun _ _ a b => by rw [map_add]; exact add_mem a b
  obtain ⟨v, hv⟩ := exists_natTrans (F := 𝟭 _) (F' := β.times R V) (β.deg (c - b)) (β.deg c)
    (fun M => (β.el M V).symm.toLinearMap ∘ₗ ⟨⟨(· ⊗ₜ w), fun _ _ => add_tmul ..⟩, fun _ _ => rfl⟩)
    (fun M x (t : Tot M) => (β.el M V).injective (by simp [smul_tmul'])) (fun {M N} g (t : Tot M) => (β.el N V).injective (by simp))
    fun M g m => β.mem_range ((β.el M V).apply_symm_apply _ ▸ β.tmul_mem ⟨m, rfl⟩ hw (by rw [map_sub]; abel))
  refine ⟨u, v, fun M a m => (congrArg (β.el M V) (hv M a _)).trans (((β.el M V).apply_symm_apply _).trans ((congrArg (· ⊗ₜ w) (hu M a m)).trans ?_))⟩
  change f M (β.el M V _) ⊗ₜ w = _
  induction β.el M V (Tot.of _ (a + 0) m) <;> simp_all [f, add_tmul, smul_tmul]

variable [IsNoetherianRing X.A]

theorem exists_esize_bundle_le [Module.Finite X.A V] (flat : X.FlatOn .univ V) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (P : GradedComplex 𝒜 R),
    esize ((𝔸.Q R).obj ((β.timesComplex R V).obj P)) ≤ C * esize ((𝔸.Q R).obj P) := by
  have push (R : Type) [Ring R] [BigLength R] (K : GradedComplex 𝒜 R) :
      esize (((space r).Q R).obj (((𝔸.toSpace.res R).mapHomologicalComplex _).obj K)) = esize ((𝔸.Q R).obj K) :=
    (esize_iso ((𝔸.toSpace.localisationCompPushIso R).app K)).symm.trans (Hom.esize_push ..)
  let mul (R : Type) [Ring R] (P : GradedComplex 𝒜 R) y a b := ((𝔸.mulOver R y a b).mapHomologicalComplex _).app ((β.timesComplex R V).obj P)
  obtain ⟨n, h⟩ := β.exists_pow (fun g y => ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] P, Pairing.Small (mul R P y 0 g) (C * esize ((𝔸.Q R).obj P)))
    (fun g => ⟨0, fun R _ _ P => (show mul R P 0 0 g = 0 from HomologicalComplex.hom_ext _ _ fun _ => GrMod.hom_ext fun _ => map_zero _) ▸ small_zero⟩)
    (fun g a b ⟨C, h⟩ ⟨D, h'⟩ => ⟨C + D, fun R _ _ P => by
      convert small_add (h R P) (h' R P) using 1
      exacts [HomologicalComplex.hom_ext _ _ fun _ => GrMod.hom_ext fun _ => map_add .., by simp [add_mul]]⟩)
    (fun d y hy g b h => h.imp fun _ h R _ _ P => let ⟨L, u, v, e, l⟩ := h R P; ⟨L, u, v ≫ mul R P y g (d + g), by
      rw [reassoc_of% e]
      exact HomologicalComplex.hom_ext _ _ fun _ => GrMod.hom_ext fun _ => GrMod.act_comp' _ (by simpa) .., l⟩)
    fun y => by
      obtain ⟨s, n, ⟨F⟩⟩ := flat.exists_frame (Set.mem_univ y)
      choose C h using fun l => 𝔸.exists_esize_twist_le (β.deg (s.deg - F.deg l))
      refine ⟨s, n, ∑ l, C l, fun R _ _ P => ?_⟩
      choose u v e using fun l => β.exists_through (R := R) (F.vec_mem l) (F.coord_mem l)
      let T {F F' : _ ⥤ GrMod 𝒜 (ModuleCat.{0} R)} [F.Additive] [F'.Additive] (u : F ⟶ F') :=
        ((𝔸.toSpace.res R).mapHomologicalComplex _).map ((u.mapHomologicalComplex _).app P)
      have sum (t : Finset _) : Pairing.Small (∑ l ∈ t, T (u l) ≫ T (v l)) (∑ l ∈ t, C l * esize ((𝔸.Q R).obj P)) := by
        induction t using Finset.cons_induction with
        | empty => exact small_zero
        | cons l t _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact small_add ⟨_, _, _, rfl, (push ..).trans_le ((esize_iso ((𝔸.twistQ R _).app P)).symm.trans_le (h l R _))⟩ ih
      have eq : mul R P (algebraMap _ _ s.val) 0 (β.deg s.deg) = ∑ l, T (u l) ≫ T (v l) := HomologicalComplex.hom_ext _ _ fun j => GrMod.hom_ext fun a => by
        refine .trans ?_ ((HomologicalComplex.eval _ _ j ⋙ GrMod.eval _ _ a).map_sum (fun l => T (u l) ≫ T (v l)) .univ).symm
        have key M a : ((β.times R V).obj M).act (a + 0) (a + β.deg s.deg) (algebraMap _ _ s.val) = ∑ l, ((u l ≫ v l).app M).app a := by
          refine ModuleCat.hom_ext <| LinearMap.ext fun m => Tot.of_injective ((β.times R V).obj M) _ <| (β.el M V).injective ?_
          rw [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum, map_sum, Finset.sum_congr rfl fun l _ => e l M a m,
            Tot.of_act _ (by simpa using β.mem s.mem), elementMap_smul, algebraMap_smul]
          induction β.el M V (Tot.of _ (a + 0) m) with
          | add _ _ a b => simp only [smul_add, map_add, Finset.sum_add_distrib, a, b]
          | tmul t v => simp only [LinearMap.lTensor_tmul, LinearMap.smulRight_apply, ← tmul_sum, F.sum_coord]; simp
        exact key ..
      rw [Nat.cast_sum, Finset.sum_mul, eq]; exact sum _
  choose C h using h
  obtain ⟨D, le⟩ := (space r).exists_esize_Q_le_of_factor n (ι := fun _ => Unit) fun _ _ => 0
  refine ⟨D * ∑ i, C i, fun R _ _ P => ?_⟩
  obtain ⟨L, l, f⟩ := exists_common (h · R P) .univ
  grw [Nat.cast_mul, mul_assoc, Nat.cast_sum, Finset.sum_mul, ← l]
  refine ((esize_iso (((𝔸.twistZero R).app _).symm ≪≫ (𝔸.twistQ R 0).app _)).trans (push ..).symm).trans_le (le R _ L fun i => ?_)
  obtain ⟨u, v, e⟩ := f i (Finset.mem_univ i)
  exact exists_factor _ u v e

theorem exists_esize_le [Module.Finite X.A V] (t : Pairing.Tame V Z N) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (P : GradedComplex 𝒜 R),
    (∀ n, 𝔸.acyclic R Z N (P.X n)) → esize ((𝔸.Q R).obj ((β.timesComplex R V).obj P)) ≤ C * esize ((𝔸.Q R).obj P) := by
  induction N generalizing V with
  | zero => exact (β.exists_esize_bundle_le t.flatOn).imp fun _ h R _ _ P _ => h R P
  | succ N ih =>
    obtain ⟨_, d, u, s⟩ := V.exists_finite_free
    obtain ⟨C, h⟩ := ih (V := .ker u) (t.ker s)
    obtain ⟨D, h'⟩ := β.exists_esize_bundle_le (V := X.free d) flatOn_of_flat
    refine ⟨C + D, fun R _ _ P a => ?_⟩
    let i := Variety.Mod.incl _ u.hom.ker
    have e : Exact i u := LinearMap.exact_subtype_ker_map u.hom
    grw [Nat.cast_add, add_mul, ← h' R P, ← h R P fun n _ _ _ f g i e s t => a n f g i e s (t.mono N.le_succ)]
    exact (𝔸.isTri_Q_of_short (S := β.timesShortComplex P e.apply_apply_eq_zero) fun n =>
      β.short (u := i) (a n) Subtype.val_injective e s ((t.ker s).mono N.le_succ) t.flat).isExt.esize_right_le_add

end RamanujanBound.Axes.Base
