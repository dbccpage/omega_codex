import Gln.GaussianModel.RankTwo.SignComparison.Halving
import Gln.GaussianModel.RankTwo.SignComparison.Places.Reciprocity
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Basic

noncomputable section
namespace RankTwoForms.Same.Places
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Points Arithmetic Lin.Sub ValuedField Filter Topology

variable {L : Lin} [World L] [Sheaves L] [GaussianFoundations.Places L] [Large L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Taylor] [Q.Reciprocity] {τ : Scale}
  {W : AllFields τ L} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {C : Closure Θ} {F F' : Far W} {c c' θ ε : ℝ} {A B : L.Sub κ} {g g' : C.G}
  {X : (FieldUltrapower infinity L).Sub ι}

theorem expr_mem (a : C.field A) (b : C.field B) (f : Mat κ ι) : C.germs C.field ((udiag infinity L A ⊓ C.far B).map f) :=
  Class.map _ (Class.inf _ (C.udiag_mem a) (C.far_mem b))

theorem exists_expr (x : C.germs C.field X) (e : 0 < ε) : ∃ (κ : Type) (_ : Finite κ) (f : Mat κ ι) (A B : _), C.field A ∧ C.field B ∧
    dist X ((udiag infinity L A ⊓ C.far B).map f) ≤ ε ∧ ∀ᶠ t in remote, dist (C.fn X t 1) ((A ⊓ C.move t 1 B).map f) ≤ ε := by
  obtain ⟨κ, _, f, A, B, a, b, d⟩ := (C.isFunction_fn X).near ε e
  replace d := d.mono fun _ d => d 1
  exact ⟨κ, _, f, A, B, a, b, by simpa only [C.germ_fn x, C.germ_expr a b] using (C.isFunction_fn X).dist_le (C.isFunction_expr a b f) d, d⟩

theorem tendsto_generic (a : C.field A) (b : C.field B) :
    Tendsto (fun p : LogLeg × C.G => rk (A ⊓ C.move p.1 p.2 B)) (comap (·.1.1) (cocompact ℝ)) (𝓝 (rk (udiag infinity L A ⊓ C.far B))) := by
  have k := ((Closure.IsFunction.const (F := C.field) a).inf (.move b)).tendsto_rk
  rw [(Closure.IsFunction.const (F := C.field) a).germ_inf (.move b), C.germ_const] at k
  obtain ⟨⟨Z, N⟩, a, b⟩ := ((Maass.Legs.eventually_mem_covers C.isClosure_base a).and (Maass.Legs.eventually_mem_covers C.isClosure_base b)).exists
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := GaussianFoundations.Integers.CoversAreCurves.out N
  obtain ⟨y, h⟩ := (Rules.distant_inf R.curve (R.alg a) (R.alg b)).exists
  choose u p e using C.exists_restriction N
  have t := (h.comp (f := fun p : LogLeg × C.G => u p.1 p.2) ((tendsto_comap_iff.2 (tendsto_comap.congr fun q : LogLeg × C.G => (p q.1 q.2).symm)).mono_right
    (comap_cocompact_le Z.continuous_pos))).congr (f₂ := fun p => rk (A ⊓ C.move p.1 p.2 B)) fun q => by
      simp only [Function.comp, R.tr_ext b, e _ _ b, ← Hom.map_inf, Emb.rk_eq]
  rwa [tendsto_nhds_unique (t.mono_left ((tendsto_remote.1 tendsto_comap).mono_right atTop_le_cocompact).le_comap) k] at t

variable (C) in
theorem exists_flow (s : LogLeg) (z : s.2.2 = 0) :
    ∃ σ : PartialFieldEmb (C.germs C.field) (FieldUltrapower infinity L), (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : (FieldUltrapower infinity L).Sub ι⦄, C.germs C.field X → C.germs C.field (σ X)) ∧
    (∀ {ι : Type} [Finite ι] {A : L.Sub ι}, C.field A → σ (udiag infinity L A) = udiag infinity L (C.move s 1 A) ∧ σ (C.far A) = C.far (C.move s 1 A)) ∧
    ∀ {ι : Type} [Finite ι] {A : Posn → L.Sub ι}, Q.IsFn₂ A → σ (C.germ fun t _ => A (posn t)) = C.germ fun t _ => Square.scale Θ (posn s) (posn s) A (posn t) := by
  have lim {ι : Type} [Finite ι] {B : L.Sub ι} (b : C.field B) := (Closure.IsFunction.move (C := C) b).hasLim (fun t => t) fun _ => 1
  let σ := (PartialFieldEmb.uprod infinity fun _ => C.move s 1).restrict ((C.germs_le (F := C.field)).2 ⟨fun _ _ A a => ⟨fun _ => A, inferInstance, fun _ => a, ulim_const_eq_ultrapowerDiagonal A⟩,
    fun _ _ _ b => ⟨_, lim b, fun _ => C.move_mem _ _ b, rfl⟩⟩)
  have legs {ι : Type} [Finite ι] {A : L.Sub ι} (a : C.field A) : σ (udiag infinity L A) = udiag infinity L (C.move s 1 A) ∧ σ (C.far A) = C.far (C.move s 1 A) := by
    have := lim a
    simp only [← ulim_const_eq_ultrapowerDiagonal, C.far_apply, Closure.germ, σ, PartialFieldEmb.restrict_apply]
    rw [PartialFieldEmb.uprod_ultralimit _ fun _ => a, PartialFieldEmb.uprod_ultralimit _ fun _ => C.move_mem _ _ a]
    simp only [← move_swap C s _ a z, and_self]
  refine ⟨σ, fun _ _ _ x => ((C.germs_le (E := σ.preimage (C.germs C.field))).2 ⟨fun _ _ _ a => ⟨C.udiag_mem a, ?_⟩, fun _ _ _ a => ⟨C.far_mem a, ?_⟩⟩ x).2, legs, fun a => ?_⟩
  · change C.germs _ (σ _); rw [(legs a).1]; exact C.udiag_mem (C.move_mem _ _ a)
  · change C.germs _ (σ _); rw [(legs a).2]; exact C.far_mem (C.move_mem _ _ a)
  have := a.hasLim posn
  simp only [Closure.germ, σ, PartialFieldEmb.restrict_apply, Square.scale, add_sub_cancel_right, ← move_tr C s 1 (a.mem _)]
  exact PartialFieldEmb.uprod_ultralimit _ fun _ => C.le (a.mem _)

theorem tendsto_back (F : Far W) (ξ : LogLeg) : Tendsto (fun i => ξ.1 - (F.p i).leg.log.1) F.𝒰 (cocompact ℝ) :=
  (tendsto_atBot_add_const_left _ ξ.1 (tendsto_neg_atTop_atBot.comp (tendsto_remote.1 (tendsto_log F)))).mono_right atBot_le_cocompact

namespace Ends
variable (P : Ends C F g) (ξ : LogLeg)

theorem exists_emb_udiag_far_eq : ∃ r : PartialFieldEmb (C.germs C.field) F.K, ∀ {κ : Type} [Finite κ] {A : L.Sub κ}, C.field A → r (udiag infinity L A) = P.β A ∧ r (C.far A) = P.α (C.move ξ 1 A) := by
  obtain ⟨r, first, second⟩ := PartialFieldEmb.exists_sup (P.β.comp ((udiag infinity L).toPartialFieldEmb C.field).symm fun _ _ _ => PartialFieldEmb.symm_mem _)
    ((P.α.comp (C.move ξ 1) fun _ _ _ => C.move_mem _ _).comp C.far.symm fun _ _ _ => PartialFieldEmb.symm_mem _) (by
      rintro ι _ _ _ ⟨B, b, rfl⟩ ⟨A, a, rfl⟩
      have m := C.move_mem ξ 1 b
      have := ((Closure.IsFunction.const (F := C.field) m).inf (.move a)).hasLim (fun i => (F.p i).leg.log) fun _ => g
      have e := P.expr (1 : Mat ι ι) m a
      simp only [Lin.Sub.map_one] at e
      change rk (P.α (C.move ξ 1 (C.far.symm (C.far B))) ⊓ P.β (((udiag infinity L).toPartialFieldEmb C.field).symm ((udiag infinity L).toPartialFieldEmb C.field A))) = _
      rw [C.far.symm_apply_apply b, PartialFieldEmb.symm_apply_apply _ a, e, inf_comm (b := (udiag infinity L).toPartialFieldEmb C.field A)]
      obtain ⟨r, t⟩ := C.distant m a
      have big := tendsto_remote.1 (tendsto_log F)
      let s (i) : LogLeg := ((F.p i).leg.log.1, 0)
      refine (F.limit.rk_lim_eq (t.comp (f := fun i => ((F.p i).leg.log, g)) (tendsto_comap_iff.2 (tendsto_log F)))).trans <|
        tendsto_nhds_unique (t.comp (f := fun i => (s i, 1)) (tendsto_comap_iff.2 (tendsto_remote.2 big))) <|
          ((tendsto_generic a b).comp (f := fun i => (ξ + -s i, 1)) (tendsto_comap_iff.2 (tendsto_back F ξ))).congr fun i => ?_
      dsimp only [Function.comp]
      rw [← (C.move (-s i) 1).rk_eq (C.field.inf m (C.move_mem _ _ a)), PHom.map_inf _ m (C.move_mem _ _ a), ← move_swap C (-s i) ξ b rfl, C.move_move (-s i) _ _ _ b,
        C.move_move (s i) _ _ _ a, inf_comm, add_comm]
      simp [C.move_zero _ a, C.gal.one_apply a])
  refine ⟨r.restrict (C.germs_le.2 ⟨fun _ _ A a => SubField.sup_left ⟨A, a, rfl⟩, fun _ _ B b => SubField.sup_right ⟨B, b, rfl⟩⟩), fun {_ _ A} a =>
    ⟨(first ⟨A, a, rfl⟩).trans (congrArg (P.β ·) (PartialFieldEmb.symm_apply_apply _ a)), (second ⟨A, a, rfl⟩).trans (congrArg (P.α <| C.move ξ 1 ·) (C.far.symm_apply_apply a))⟩⟩

@[irreducible] def ref : PartialFieldEmb (C.germs C.field) F.K := (P.exists_emb_udiag_far_eq ξ).choose

theorem ref_udiag_inf_far (a : C.field A) (b : C.field B) : P.ref ξ (udiag infinity L A ⊓ C.far B) = P.β A ⊓ P.α (C.move ξ 1 B) := by
  rw [PHom.map_inf _ (C.udiag_mem a) (C.far_mem b), ref, ((P.exists_emb_udiag_far_eq ξ).choose_spec a).1, ((P.exists_emb_udiag_far_eq ξ).choose_spec b).2]

theorem ref_map_udiag_inf_far (a : C.field A) (b : C.field B) (f : Mat κ ι) : P.ref ξ ((udiag infinity L A ⊓ C.far B).map f) = (P.β A ⊓ P.α (C.move ξ 1 B)).map f := by
  rw [PHom.map_map _ _ (Class.inf _ (C.udiag_mem a) (C.far_mem b)), P.ref_udiag_inf_far ξ a b]

theorem ref_germ_eq_lim {A : Posn → L.Sub ι} (h : Q.IsFn₂ A) : P.ref ξ (C.germ fun t _ => A (posn t)) = F.limit.lim fun i => Θ.tr (F.p i).frob (A (posn ξ - (F.p i).frob)) := by
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨R, r, d⟩ := h.exists_rat (half_pos e)
  have k := r.isFn₂ (Q := Q)
  have lim {A : Posn → L.Sub ι} (h : Q.IsFn₂ A) : HasLim fun i => Θ.tr (F.p i).frob (A (posn ξ - (F.p i).frob)) :=
    let ⟨_, c, o⟩ := h.sites; .of_on c fun _ => (Θ.tr _).on (h.mem _) (o _)
  have := lim h; have := lim k
  have x := isFunction C h.toIsFn C.le; have y := isFunction C k.toIsFn C.le
  have eq : P.ref ξ (C.germ fun t _ => R (posn t)) = F.limit.lim fun i => Θ.tr (F.p i).frob (R (posn ξ - (F.p i).frob)) := by
    obtain ⟨_, _, X, B, f, a, b, e⟩ := r
    have q := P.ref_map_udiag_inf_far ξ (C.le a) (C.le b) f
    rw [← C.germ_expr (C.le a) b, inf_comm (P.β X), P.expr f (C.move_mem _ _ (C.le b)) (C.le a)] at q
    simpa only [e, tr_expr a b, move_tr C _ _ a, move_tr C _ _ b] using! q
  refine (dist_triangle_right _ _ (P.ref ξ (C.germ fun t _ => R (posn t)))).trans ((add_le_add ?_ ?_).trans_eq (add_halves ε))
  · rw [(P.ref ξ).dist_eq x.algebraic.mem y.algebraic.mem]; exact x.dist_le y (tendsto_toLogPosition (Posn.atTop_le_cocompact d))
  rw [eq]
  exact F.limit.dist_lim_le (((tendsto_comap_iff (f := fun i => posn ξ - (F.p i).frob) (g := Prod.fst) |>.2 (tendsto_back F ξ)).eventually (comap_cocompact_le continuous_fst d)).mono fun i l =>
    ((Θ.tr _).dist_eq (h.mem _) (k.mem _)).trans_le l)

theorem eventually_excMod_ref_lim_le (x : C.germs C.field X) (e : 0 < ε) :
    ∃ θ > 0, ∀ᶠ t in remote, ∀ ξ, ‖ξ - t‖ ≤ θ → excMod θ (P.ref ξ X) (F.limit.lim fun _ => C.fn X t 1) ≤ ε := by
  obtain ⟨η, p, rfl⟩ : ∃ η > 0, ε = 6 * η := ⟨ε / 6, by positivity, by ring⟩
  obtain ⟨κ, _, f, A, B, a, b, d, near⟩ := exists_expr x p
  obtain ⟨h, q, depth⟩ := P.exists_depth a p
  have fn := C.isFunction_expr a b f
  obtain ⟨δ, r, V, v, unif⟩ := fn.uniform p
  obtain ⟨θ, pos, small⟩ := exists_between (lt_min q r)
  rw [lt_min_iff] at small
  obtain ⟨T, ranks⟩ := eventually_remote.1 ((fn.eventually_rk p).and ((C.isFunction_expr a b (1 : Mat κ κ)).eventually_rk p))
  refine ⟨θ, pos, ?_⟩
  filter_upwards [near, unif, (tendsto_remote.1 tendsto_id).eventually_ge_atTop (T + θ)] with t near unif (late : _ ≤ t.1) ξ l
  obtain ⟨r₁, r₂⟩ := ranks ξ (by linarith [abs_le.1 (show |ξ.1 - t.1| ≤ θ from (norm_fst_le _).trans l)])
  specialize r₁ 1; specialize r₂ 1
  replace unif := unif (ξ - t) (l.trans_lt small.2) 1 (mem_of_mem_nhds v) 1
  rw [sub_add_cancel, one_mul] at unif
  have m := C.move_mem ξ 1 b
  have both := C.field.inf a m
  rw [← (P.ref ξ).dist_eq x (expr_mem a b f), P.ref_map_udiag_inf_far ξ a b] at d
  rw [C.germ_expr a b, ← (P.ref ξ).rk_eq (expr_mem a b f), P.ref_map_udiag_inf_far ξ a b, ← P.α.rk_eq (C.field.map both)] at r₁
  rw [C.germ_expr a b, Lin.Sub.map_one, Lin.Sub.map_one, ← (P.ref ξ).rk_eq (Class.inf _ (C.udiag_mem a) (C.far_mem b)), P.ref_udiag_inf_far ξ a b, ← P.α.rk_eq both] at r₂
  have last : dist (P.α ((A ⊓ C.move ξ 1 B).map f)) (F.limit.lim fun _ => C.fn X t 1) ≤ η + η := by
    rw [P.fst _ (C.field.map both)]; exact F.limit.dist_lim_le (.of_forall fun _ => (dist_triangle_right ..).trans (add_le_add unif near))
  generalize C.move ξ 1 B = B at *
  have k₁ := red_le_excMod (P.α A) (P.α B) pos
  have k₂ := rk_map_red_le_test f (P.α (A ⊓ B)) pos
  rw [P.red_fst a, P.red_fst m, P.j.exc_apply_apply a m, ← P.α.exc_apply_apply a m] at k₁
  rw [P.red_fst both, ← PHom.map_map _ _ both, P.j.rk_eq (C.field.map both), ← P.α.rk_eq (C.field.map both)] at k₂
  simp only [P.α.map_map _ both, P.α.map_inf a m] at k₂ r₁ r₂ last
  have le (X Y : F.K.Sub ι) := (reducedExcess_le_excess X Y pos).trans (excess_le_dist₂ ..)
  set U := P.α A ⊓ P.α B
  set U' := P.β A ⊓ P.α B
  have h₁ : excMod θ U' (P.α A) ≤ η := (excMod_le_excMod pos small.1.le inf_le_left le_rfl).trans ((excMod_le_distMod _ _ q.le).trans ((distMod_comm ..).trans_le depth))
  have h₂ : excMod θ U' (P.α B) = 0 := excMod_of_le inf_le_right
  linarith [excMod_inf_le U' (P.α A) (P.α B) pos, excMod_swap U' U pos, excMod_map_le f U U' pos, excMod_swap (U.map f) (U'.map f) pos, abs_lt.1 r₁, abs_lt.1 r₂,
    (le ..).trans d, (le ..).trans last, excMod_triangle (P.ref ξ X) (U'.map f) (U.map f) pos, excMod_triangle (P.ref ξ X) (U.map f) (F.limit.lim fun _ => C.fn X t 1) pos]

theorem test_point_eval_eq_test_ref {H : Arithmetic.Path W} (P' : Ends C H.toFar g') (u : F.HasUnit Q c) (u' : H.HasUnit Q c') (p : 0 < θ) (m : Mat ι μ) (x : C.germs C.field X) :
    test (θ * c') m (H.limit.point (C.eval (tendsto_leg H) (fun _ => g') X)) = test (θ * c) m (P.ref H.ξ X) := by
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨κ, _, f, A, B, a, b, d, -⟩ := exists_expr x (half_pos e)
  refine (dist_triangle_right _ _ (test (θ * c) m (P.ref H.ξ ((udiag infinity L A ⊓ C.far B).map f)))).trans ((add_le_add ?_ ?_).trans_eq (add_halves ε))
  · have k := (P'.agree P u' u p f m a (C.move_mem H.ξ 1 b)).symm
    rw [P'.expr f a (C.move_mem _ _ b)] at k
    simp only [C.move_move _ _ _ _ b H.cls_eq, one_mul, Pair.swap] at k
    rw [P.ref_map_udiag_inf_far _ a b, k, ValuedLimit.lim, ← eval_expr C (tendsto_add_log H.toFar H.ξ) (fun _ => g') a b, ← eval_path]
    exact (abs_test_sub_le _ _ _ (mul_pos p u'.pos)).trans ((distMod_le_dist _ _ (mul_pos p u'.pos)).trans ((H.limit.point.dist_le ..).trans
      (((C.eval ..).dist_eq x (expr_mem a b f)).trans_le d)))
  exact (abs_test_sub_le _ _ _ (mul_pos p u.pos)).trans ((distMod_le_dist _ _ (mul_pos p u.pos)).trans (((P.ref _).dist_eq x (expr_mem a b f)).trans_le d))

theorem test_flow {s : LogLeg} (z : s.2.2 = 0) {σ : PartialFieldEmb (C.germs C.field) (FieldUltrapower infinity L)} (mem) (u : F.HasUnit Q c) (p : 0 < θ) (m : Mat ι μ) (x : C.germs C.field X)
    (h : ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, C.field A → σ (udiag infinity L A) = udiag infinity L (C.move s 1 A) ∧ σ (C.far A) = C.far (C.move s 1 A)) :
    test θ m (P.ref ξ X) = test (s.1.exp * θ) m ((P.ref ξ).comp σ mem X) := by
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨κ, _, f, A, B, a, b, d, -⟩ := exists_expr x (half_pos e)
  have near (r : PartialFieldEmb (C.germs C.field) F.K) {θ} (p : 0 < θ) := (abs_test_sub_le m _ _ p).trans ((distMod_le_dist _ _ p).trans ((r.dist_eq x (expr_mem a b f)).trans_le d))
  have eq := (P.agree_move u (div_pos p u.pos) s z).swap f m a (C.move_mem ξ 1 b)
  rw [mul_assoc, div_mul_cancel₀ _ u.pos.ne'] at eq
  refine (dist_triangle_right ..).trans ((add_le_add (near (P.ref ξ) p) (le_of_eq_of_le ?_ (near ((P.ref ξ).comp σ mem) (mul_pos s.1.exp_pos p)))).trans_eq (add_halves ε))
  rw [Real.dist_eq]; congr 2
  rw [PartialFieldEmb.comp_apply, σ.map_map _ (Class.inf _ (C.udiag_mem a) (C.far_mem b)), σ.map_inf (C.udiag_mem a) (C.far_mem b), (h a).1, (h b).2, P.ref_map_udiag_inf_far ξ a b,
    P.ref_map_udiag_inf_far ξ (C.move_mem _ _ a) (C.move_mem _ _ b), move_swap C s ξ b z]
  exact eq

end Ends

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} [H : Q.HasMembers Y] (𝔈 : Algebraic R Θ)
  {f : SitedFieldEmbedding S.const.lin F.K}

theorem embedsAt (r : PartialFieldEmb (𝔈.germs 𝔈.field) F.K) {ξ : LogLeg} {a b : Leg} (hb : a.log + ξ = b.log) (h : ∀ {ι : Type} [Finite ι] {A : Posn → L.Sub ι}, Q.IsFn₂ A →
      r (𝔈.germ fun t _ => A (posn t)) = F.limit.lim fun i => Θ.tr ((F.p i).frob + posn a.log) (A (posn ξ - (F.p i).frob))) :
    F.EmbedsAt R (r.toSitedFieldEmbedding.comp 𝔈.f) (fun i => a * (F.p i).leg) fun _ => b := by
  refine ⟨fun x => ?_, fun g m e => ?_⟩ <;> rw [SitedFieldEmbedding.comp_apply, PartialFieldEmb.toFEmb_apply, 𝔈.comm]
  · rw [S.const.incl_toLin (R.base_le x), R.atLegs_base _ x, ← 𝔈.germ_const, h (.const (Θ.neutral_mem (R.neutral x)))]
    exact congrArg _ (funext fun _ => Θ.cover.act.const _ (R.neutral x))
  · rw [S.const.incl_toLin (S.const_value ..), Legs.atLegs_fn (σ := fun t => t) _ infinity_le]
    refine (h (H.isFn _ m)).trans (congrArg _ (funext fun i => ?_))
    exact Square.HasMembers.tr_fn_eq Y ⟨g, e⟩ m Q ((_root_.map_add posn ..).trans (add_comm (posn a.log) (F.p i).frob)) (by rw [← hb, _root_.map_add]; abel)

omit [Q.Taylor] [Q.Reciprocity] [Q.Crossings] H in
theorem exists_const (r : PartialFieldEmb (𝔈.germs 𝔈.field) F.K) {s t : F.I → Posn}
    (h : ∀ {ι : Type} [Finite ι] {A : Posn → L.Sub ι}, Q.IsFn₂ A → r (𝔈.germ fun t _ => A (posn t)) = F.limit.lim fun i => Θ.tr (s i) (A (t i))) :
    ∃ k : SubField 𝔈.coeff.k, k.Rich ∧ ⊤ ≤ old k ∧ ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (m : Mat ι κ) X, k X → ∀ θ > 0, test θ m (r.toSitedFieldEmbedding X) = rk (X.map m) := by
  have c := Integers.rich (L := L) le_rfl
  have o {ι : Type} [Finite ι] {X : L.Sub ι} : old (constants L) X := exchangeable_of_constants_le le_rfl X
  let k := ((constants L).image (udiag infinity L)).preimage (𝔈.germs 𝔈.field).incl
  have e : k.image (𝔈.germs 𝔈.field).incl = (constants L).image (udiag infinity L) := by
    apply SubField.image_preimage; rw [SubField.range_incl]
    rintro _ _ _ ⟨X, n, rfl⟩; exact 𝔈.udiag_mem ((Θ.constants_le.trans 𝔈.le) n)
  have rich : k.Rich := .of_image _ (e ▸ c.image _)
  refine ⟨k, rich, fun _ _ X _ => (rich.exchangeable_image_iff (SubField.incl _)).1 (e ▸ 𝔈.germs_le.2 ⟨fun _ _ _ _ => (c.exchangeable_image_iff _).2 o, fun _ _ _ y => ?_⟩ (SubField.incl_mem _ X)),
    fun _ _ _ _ m X ⟨Z, n, e⟩ θ p => ?_⟩
  · exact c.compatible_with_map 𝔈.far (Θ.constants_le.trans 𝔈.le) (fun _ _ X n => ⟨X, n, by simp only [𝔈.far_apply, 𝔈.move_const _ _ n, 𝔈.germ_const]⟩) y o
  rw [← (SubField.incl _).rk_eq (X.map m), Hom.map_map, PartialFieldEmb.toFEmb_apply, ← show udiag infinity L Z = SubField.incl _ X from e, ← Hom.map_map, Emb.rk_eq,
    ← 𝔈.germ_const, h (.const (Θ.neutral_mem n))]
  simp only [Θ.tr_neutral _ n]
  exact F.limit.test_lim_eq (by simp [testAt_neutral _ _ _ _ n]) p

theorem exists_reference [Nonempty Θ.Over] (u : F.HasUnit Q c) (fine : Tendsto (fun i => (F.p i, F.v i)) F.𝒰 (most Θ.primes)) (good : F.IsGood R f) : ∃ ρ : 𝔈.Reference good,
    Same.Homogeneous Q (ρ.hom 0) ∧ ∀ (P : Arithmetic.Path W) (B : P.Chosen R (Canonical R)) c g, P.HasUnit Q c → Cancels 𝔈.toClosure P.𝒰 P.x g →
      ∃ e : 𝔈.coeff.Hom B.shallow.coeff, 𝔈.Evaluates g e ∧ Same.Alike Q e (ρ.hom P.ξ) := by
  obtain ⟨_, k⟩ := exists_cancels 𝔈.toClosure fine
  obtain ⟨E⟩ := nonempty_ends u k
  refine ⟨⟨fun ξ => ⟨(E.ref ξ).toSitedFieldEmbedding, (embedsAt (Q := Q) 𝔈 _ (ξ := ξ) (a := 1) (b := .exp ξ) (zero_add _) (fun a => by simpa only [Leg.log_one, _root_.map_zero, add_zero] using E.ref_germ_eq_lim ξ a)).unique
    (good.embeds.scaled (F.isFar_mul _ _))⟩, fun X _ => E.eventually_excMod_ref_lim_le (SubField.incl_mem _ X)⟩, ?_, fun P B c' g u' k => ?_⟩
  · obtain ⟨σ, mem, legs, fn⟩ := exists_flow (Q := Q) 𝔈.toClosure (Leg.real (1 / 2)).log rfl
    have eq {ι : Type} [Finite ι] {A : Posn → L.Sub ι} (a : Q.IsFn₂ A) :
        (E.ref 0).comp σ mem (𝔈.germ fun t _ => A (posn t)) = F.limit.lim fun i => Θ.tr ((F.p i).frob + posn (Leg.real (1 / 2)).log) (A (posn 0 - (F.p i).frob)) := by
      rw [PartialFieldEmb.comp_apply, fn a, E.ref_germ_eq_lim _ (Square.Reciprocity.isFn_scale _ _ a)]
      congr 1; funext i
      rw [Square.scale, add_sub_cancel_right, add_comm]; exact Θ.cover.act.apply_apply _ _ (a.mem _)
    refine ⟨((SubField.toLin _).comp σ mem).toSitedFieldEmbedding, ⟨_, (embedsAt 𝔈 _ (add_zero _) eq).unique (good.embeds.scaled (F.isFar_mul _ _))⟩,
      SitedFieldEmbedding.ext fun _ _ X => congrArg (E.ref 0 ·) (SubField.incl_toLin (mem (SubField.incl_mem _ X))).symm,
      ⟨_, (Leg.real (1 / 2)).log.1.exp_pos, fun _ _ _ _ m X θ p => E.test_flow 0 (s := (Leg.real (1 / 2)).log) rfl mem u p m (SubField.incl_mem _ X) legs⟩, exists_const 𝔈 _ eq, fun a => ?_⟩
    obtain ⟨X, e⟩ := SubField.exists_incl _ (isFunction 𝔈.toClosure a.toIsFn 𝔈.le).algebraic.mem
    exact ⟨X, by simp only [PartialFieldEmb.toFEmb_apply, e, eq a, E.ref_germ_eq_lim _ a, _root_.map_zero, zero_sub, and_self]⟩
  obtain ⟨E'⟩ := nonempty_ends u' k
  refine (𝔈.exists_evaluates u' B g).imp fun e ev => ⟨ev, ⟨c / c', div_pos u.pos u'.pos, fun _ _ _ _ m X θ p => ?_⟩, exists_const (Q := Q) 𝔈 _ (E.ref_germ_eq_lim _), fun a => ?_⟩
  · have := E.test_point_eval_eq_test_ref E' u u' (div_pos p u'.pos) m (SubField.incl_mem _ X)
    rw [div_mul_cancel₀ _ u'.pos.ne', div_mul_comm] at this
    rw [ev]; exact this
  have y := isFunction 𝔈.toClosure a.toIsFn 𝔈.le
  obtain ⟨X, e⟩ := SubField.exists_incl _ y.algebraic.mem
  refine ⟨X, (ev X).trans (congrArg (P.limit.point ·) ?_), (congrArg (E.ref _ ·) e).trans (E.ref_germ_eq_lim _ a)⟩
  exact (eval_path _ P (fun _ => g) (SubField.incl _ X)).trans (by rw [e, 𝔈.eval_germ _ _ y]; simp only [_root_.map_add]; rfl)

end RankTwoForms.Same.Places
