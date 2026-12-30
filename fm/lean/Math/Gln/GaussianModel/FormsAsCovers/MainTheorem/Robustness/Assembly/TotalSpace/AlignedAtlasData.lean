import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.SlowerAtlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.EffectiveDivisors

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Far.Halves Polytopes Counted Diagonal.True OpHom
open Grand.Variety (emb late)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Blur.True (thetas)
open Kept (port exponents Outline)
open scoped Pointwise Grand.Volume

variable {L : Lin} [World L] [Arith L] {n d : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {P : Type} [Graph.Meets d P] [MulAction (Special n) P] {W : Counted P}

def trueFactor (H : W.Fibres 𝓖 Unit) (χ : P → Chain n) (Θ : Thetas n) (Λ : Subgroup (Special n)) {A₀ : W.Atlas} {turn : (Unit → Special n) → P → P} (R : Footed 𝓖 A₀.model turn)
    (letters : Set W.F) (slack : ℝ) (A : W.Atlas) : Factor A.model.line where
  Q j := Θ.Q χ j ∘ Prod.fst
  𝓦 := range fun x : Λ × Λ × ℕ × ℕ => hull χ (resGL n x.1.1.toGL • Θ.γ x.2.2.1) (resGL n x.2.1.1.toGL • Θ.Φ x.2.2.2) ∘ Prod.fst ⊔ 0
  bases := {Z | (R.line.Comes Z ∧ ∃ a > (0 : ℝ), R.line.size ≤ a • Z) ∧ R.line.IsInner Z}
  moves := (comap (resGL n ·.toGL) (𝓝 1) ⊓ 𝓟 Λ).map fun g : Special n => Prod.map (g⁻¹ • ·) id
  base := lined A.model (range (onBase H))
  letters := old A.model '' letters
  slack := slack

theorem vertex_le {E P : Type} (v : E → P → ℝ) {s : Finset E} {ψ} (m : ψ ∈ s) : v ψ ≤ Bridge.span₀ v s :=
  ((Finset.fold_op_rel_iff_and (op := (· ⊔ ·)) (r := fun a b : P → ℝ => b ≤ a) (f := v) (b := 0) sup_le_iff).1 le_rfl).2 ψ m

theorem res_injective : Function.Injective fun g : Special n => resGL n g.toGL := (restrictScalarsGL_injective ..).comp Matrix.SpecialLinearGroup.toGL_injective

variable [NeZero (2 * frank n - 2)] (c : Polytopes.Ready L n) {Λ : Subgroup (Special n)}

theorem exists_lift (le : ∀ g : Special n, resGL n g.toGL ∈ c.𝔾 → g ∈ Λ) : ∃ f : c.𝔾 →* Λ, ∀ g, resGL n (f g).1.toGL = g := by
  have (g : c.𝔾) : ∃ h : Λ, resGL n h.1.toGL = g := by
    obtain ⟨h, det, e⟩ := c.le g.2
    replace e : resGL n (Matrix.SpecialLinearGroup.toGL ⟨h.1, congrArg Units.val det⟩) = g := (congrArg (resGL n) (Units.ext (v := h) (by rfl))).trans e
    exact ⟨⟨_, le _ (e ▸ g.2)⟩, e⟩
  choose f e using this
  exact ⟨.mk' f fun _ _ => Subtype.ext (res_injective (by simp [e])), e⟩

variable (H : W.Fibres c.𝓖 Unit) (χ : P → Chain n) (C : H.base.Small) (j : c.M.X.F →ₒ W.F) (e : c.V →+ Exponent n)

structure IsAveragedEmbedding : Prop where
  hom_emb (a : Op (Sht (matrices L) n)) : j (emb _ _ a) = H.f () a
  hom_x (v) : j (c.M.x v) = W.x ((port H ()).exp (e v))
  exp_eq (v ψ) : v.1 = ψ.val → e v = ψ
  val {v : c.V} : v.1 ∈ thetas n → ∀ p, W.val p ((port H ()).exp (e v)) = (χ p).G (c.Θ.γ 0) - (χ p).G v.1
  hosts : ∀ᶠ A₀ in W.models, ∀ᶠ A in W.models, ∀ (good : IsGood P H C A) (R) {X : Summit.Model (P × ℝ) (d + 1 + 1)} {F : Fibred c.𝓖 X Unit} {K}
    (k : Far.Halves.Core (good.fibred A.places R) F () Prod.fst K) (f : A₀.model.Hom X (· ∘ Prod.fst)), f.change.hom = k.change.hom →
    (∀ m (ψ : (A.piece m).V), ψ.1 ∈ range ((port H ()).exp <| e ·) → k.Shares m ψ) → (∀ ψ : C.V, (W.val ·.1 (H.hom.exp ψ.1)) ∈ K.cone) → legs χ ∘ Prod.fst ∈ K.cone →
    ∃ B : k.half.AveragingModelData c.M.X (c.Θ.Q χ) true, B.hom = k.change.hom.comp j ∧ ∃ Z : Bridge.Widths A₀.model, ∀ j, B.Z.W j = Z.W j ∘ Prod.fst

variable {c H χ C j e} {sym : Special n → W.Hom W.toSource} {A₀ : W.Atlas} {R : Footed c.𝓖 A₀.model fun (g : Unit → Special n) p => (g ())⁻¹ • p} {G : Outline R.ready.B}

theorem exists_wide {P' : Type} [Divisors P'] {d' π} {X X₁ : Summit.Model P (d + 1)} {X' : Summit.Model P' d'} {h : Half X₁ X' π} {Q} (B : h.AveragingModelData c.M.X Q true) (f : X.Hom X' π)
    (Z : Bridge.Widths X) (eq : ∀ j, B.Z.W j = π (Z.W j)) : ∃ B' : h.AveragingModelData c.M.X Q true, B'.hom = B.hom ∧ ∀ j, π majorant ≤ B'.Z.W j ∧ ∃ D, IsConvex D ∧ B'.Z.W j = π D := by
  obtain ⟨⟨a, p, l⟩, b, q, narrow⟩ := And.intro (Far.Halves.exists_effective Divisors.majorant_mem X.isBig_first) B.narrow
  have low : h.Below (π majorant) (a • B.Z.W 0) := fun t z => ⟨0, zero_mem _, ((l t z).pull f).mono (by
    rw [map_sub, map_smul, map_smul, add_zero, smul_smul, mul_comm, eq]; exact sub_le_sub_right (smul_le_smul_of_nonneg_left (h.mono (Z.low 0)) (by positivity)) _)⟩
  exact ⟨B.widen (h.pull Divisors.majorant_mem) (π.map_zero.ge.trans (h.mono (majorant_pos · |>.le))) ⟨_, mul_pos p q, (narrow 0).imp fun _ k => by rw [mul_smul]; exact low.trans (k.smul p)⟩,
    rfl, fun j => ⟨le_add_of_nonneg_left (B.Z.low j), _, Divisors.add_mem (Z.convex j) Divisors.majorant_mem, by rw [map_add, ← eq]; rfl⟩⟩

theorem IsAveragedEmbedding.eventually_uncovers (E : IsAveragedEmbedding c H χ C j e) {V : Submodule ℚ W.E} [Countable V] (h : ExponentAvoidance H V) : ∀ᶠ A in W.models,
    ∃ U : Covers.HomogeneouslyGeneratedBase A.model.line (lined A.model (h.covered C)), range U.ι = lined A.model (range (onBase H)) ∧ ∀ a, U.Has (old A.model (j a)) 0 := by
  obtain ⟨w, back⟩ := (H.hom.exp.toRatLinearMap ∘ₗ (h.rooms C).subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (H.hom.injective.comp Subtype.val_injective))
  refine (Covers.eventually_uncovers (h.rooms C) H.hom (w := w ∘ₗ (.id - ((port H ()).exp.comp (port H ()).proj).toRatLinearMap)) fun ψ => by
    simpa [(port H ()).zero (h.base _)] using congr($back ψ)).mono fun A ⟨U, eq, a, b⟩ => ?_
  obtain ⟨U, eq', has⟩ := U.line
  refine U.exists_closed.imp fun V k => ⟨k.1.trans (eq'.trans (congrArg (fun s => (lined A.model s : Set A.model.line.F)) eq)), fun x => k.2 _ fun i Δ same => ?_⟩
  exact DFunLike.congr_fun (c.M.cone.ext (φ := Δ.comp ((old A.model).comp j)) (ψ := i.comp ((old A.model).comp j)) (fun s => same _ (has _ (E.hom_emb s ▸ a _)))
    fun v => same _ (has _ (E.hom_x v ▸ b _ (by simp [(port H ()).inv])))) x

set_option maxHeartbeats 3200000 in
theorem eventually_data (T : IsTotal H χ sym) (S : IsSlower H sym C R G) (E : IsAveragedEmbedding c H χ C j e) [Countable Λ] (labels : R.Γ ⊆ Λ) (blur : ∀ g : Special n, resGL n g.toGL ∈ c.𝔾 → g ∈ Λ)
    (sways : ∃ θ : c.V, Join.AbsorbsTranslations θ.1 (c.γ 0).1)
    (absorbs : Absorbs c.toSetup G.𝓡) (sub : ∀ ψ ∈ G.E, ψ.val ∈ c.V) {Θ : Thetas n} (same : c.Θ.γ = Θ.γ) (early : ∀ φ ∈ range (fun x : c.𝔾 × ℕ => x.1.1 • Θ.γ x.2) ∪ ⋃ j, Θ.Φ j, ∃ ψ ∈ G.E, Θ.γ 0 + ψ.val = φ) :
    ∀ᶠ A in W.aligned, ∃ D : Data A.model.line c, ∀ slack, D.factor slack = trueFactor H χ c.Θ Λ R (range j) slack A ∧
      (⟨D.slow, D.slowFactor slack⟩ : Σ X, Factor X) = ⟨_, trueFactor H χ c.Θ Λ R (range j) slack A₀⟩ := by
  have := c.M.countable
  let V := exponents A₀ ⊓ (LinearMap.proj (R := ℚ) (φ := fun j => (W.𝓕 j).E) (H.index ())).ker
  have : Countable V := ((countable_iUnion fun m => (inferInstanceAs (Countable (A₀.piece m).V) : ((A₀.piece m).V : Set W.E).Countable)).mono (s₁ := V)
    fun _ m => mem_iUnion.2 (eventually_exponent.1 m.1).exists).to_subtype
  obtain ⟨⟨o, inj, trivial⟩, lift, res⟩ := And.intro T.trivialUnits (exists_lift c blur)
  obtain ⟨h⟩ := nonempty_hotel (V := V) (fun ψ m => (T.base ψ).2 m.2) (fun ψ => (T.base _).1 ⟨ψ, rfl⟩) inj trivial
  obtain ⟨A', hosts⟩ := E.hosts.exists
  have own (ψ) : h.exp ((port H ()).exp ψ) = (port H ()).exp ψ := by rw [← (port H ()).inv ψ, (port H ()).same, h.own]
  have fix : h.hom.change.hom.comp j = j := c.M.cone.ext (fun a => by rw [comp_apply, E.hom_emb]; exact h.hom_emb _) fun v => by
    rw [comp_apply, E.hom_x, h.hom.change_x]; exact congrArg _ (own _)
  have legs : R.line.Comes (legs χ ∘ Prod.fst) := let ⟨_, q, _, z, e⟩ := T.legs; e ▸ (S.comes (.id _) q).smul z
  filter_upwards [h.eventually_core C A', eventually_eventuallyMapsCharts A₀ fun g : Λ => sym g, T.exceeds C, aligned_le (E.eventually_uncovers h),
    aligned_le (eventually_countable_forall.2 fun v => W.eventually_mem ((port H ()).exp (e v))),
    aligned_le (eventually_countable_forall.2 fun x : Λ × c.V => W.eventually_mem ((sym x.1).exp ((port H ()).exp (e x.2))))]
  rintro A ⟨good', f, change, core⟩ outruns exceeds ⟨U, base, weight⟩ has has'
  obtain ⟨A₁, hosts, good, k, eq, le, near⟩ := (hosts.and core).exists
  have cone {u} := S.mem_cone (A := A) (u := u) fun m _ => ((outruns 1).le m).mem
  obtain ⟨B, hom, Z, widths⟩ := hosts good someSplit k.line (andLine f) (OpHom.ext fun a => by rw [Core.line_hom, eq, ← change]; rfl)
    (fun m ψ ⟨v, i⟩ => (has v).exists.elim fun l mem => (Core.shares eq h.val (k := l) (mem_of_eq_of_mem ((congrArg h.exp i.symm).trans (own _)) mem)).line)
    (fun ψ => cone (S.comes (.id _) (Toric.isPolytope_lin ψ.1))) (cone legs)
  obtain ⟨B, hom', wide⟩ := exists_wide B (andLine f) Z widths
  replace hom (a) : B.hom a = old A.model (j a) := by rw [hom', hom]; exact congrArg (old A.model) (by rw [eq]; exact congr($fix a))
  have label (g) := onLine_spec (X := A.model) (sym g).change.hom
  have fixed (g a) : (sym g).change.hom (onBase H a) = onBase H a := ((sym g).change_emb _).trans (congrArg _ (Op.graph_inj.1 (by simp [(T.isLabel g).base])))
  have factor (g a) : (sym g).change.hom (H.f () a) = H.f () (ofFEmb (Sht.act _ (resGL n g.toGL)) a) :=
    ((sym g).change_emb _).trans (congrArg (emb _ W.F) (Op.graph_inj.1 (by simp [(T.isLabel g).factor])))
  have scalar (g v) : onLine (X := A.model) (sym g).change.hom (B.hom (c.M.x v)) = old A.model (W.x ((sym g).exp ((port H ()).exp (e v)))) := by
    rw [hom, (label g).1, E.hom_x]; exact congrArg _ ((sym g).change_x _)
  refine ⟨{
    toMoving := T.moving S.inscribes Λ outruns, half := k.line.half, hosts := B, owns j := (wide j).2, wide j := (wide j).1
    fibration := (good'.fibred A.places someSplit).line.toFibration, dim := ⟨congrArg (· + 2) T.dim, Nat.succ_ne_zero _⟩, effective := exceeds good' someSplit
    covered := lined A.model (h.covered C), covered_le := le, near, uncovers := U, weight a := hom a ▸ weight a, lift, res_lift := res
    label_base g _ m := field_le (isSub_eq (onLine (X := A.model) (sym g).change.hom).toRingHom (.id _)) ?_ m
    label_emb g a := ?_, label_x g v ψ k := ?_, scalar {g v} m theta := ?_
    footed := R.line, footed_le := labels, footed_label g := congrArg (onLine (X := A₀.model)) (S.label g), mem_cone := cone, comes_legs := legs, comes_box := ?_
    comes_polytope q := S.comes C.V.subtype.toAddMonoidHom q, majorant_le p := ?_, outline := G.line, absorbs, sub
    hom_emb a := (hom _).trans (congrArg (old A.model) ((E.hom_emb a).trans (S.factor a).symm))
    hom_x ψ := (hom _).trans (congrArg (old A.model) (by rw [E.hom_x, E.exp_eq _ ψ.1 rfl]; exact (S.x ψ).symm))
    chart_x ψ := (eventually_exponent.1 ((S.mem_iff _).1 ψ.2)).mono fun m i => (exists_scalar i).imp fun φ k =>
      ⟨fun a => (k.1 a).trans (congrArg (old A₀.model) ((congrArg _ (map_rat_smul ..).symm).trans (S.x (a • ψ)).symm)), k.2.trans (funext fun _ => T.val ..)⟩
    terms g i := by simpa only [← c.terms, same] using! early _ (.inl ⟨(g, i), rfl⟩)
    sways, low_mem := S.low_mem, box := S.box
    chart_le q := ⟨_, comes_polytope R.line (v := fun p => (A₀.model.line.val _ p).comp R.ready.B.line.exp) (fun φ : _ × ℚ => (S.chart φ.1).line φ.2) q, le_rfl⟩
    hodge a one := ?_, lower_le := S.lower_le h fun _ a b => ⟨a, b⟩, pads := S.pads }, fun slack => ?_⟩
  · rintro _ (⟨_, ⟨a, rfl⟩ | ⟨ψ, rfl⟩, rfl⟩ | ⟨q, rfl⟩)
    exacts [((label g).1 _).trans (congrArg (old A.model) (fixed g a)), ((label g).1 _).trans (congrArg (old A.model) (((sym g).change_x _).trans (congrArg _ (T.exp ..)))), (label g).2 q]
  · change onLine (X := A.model) (sym (lift g)).change.hom (B.hom _) = B.hom _
    rw [c.M.hom_emb, hom, hom, (label _).1, E.hom_emb, E.hom_emb, ← res]; exact congrArg _ (factor ..)
  · refine (scalar ..).trans (.trans (congrArg _ ?_) (hom _).symm)
    rw [c.M.hom_x, E.hom_x, E.exp_eq v ψ k, T.exp_inclusion, res, E.exp_eq _ (g.1 • ψ) (congrArg (g.1 • ·) k)]
  · exact (has' (⟨g, m⟩, v)).exists.imp fun _ i => (exists_scalar i).imp fun φ k => ⟨fun a => (k.1 a).trans (.trans (by simp only [map_rat_smul]) (scalar ..).symm),
      fun p => (congrFun k.2 p).trans (((T.move g).val ..).trans (E.val theta _))⟩
  · have zero : R.Comes 0 := by simpa using! S.unit 0
    exact (congrArg R.line.Comes (funext fun p => (box_line _ p).trans (by simp [Diagonal.Fibration.Z, Toric.seg]))).mpr
      ((S.comes C.V.subtype.toAddMonoidHom (good'.fibred A.places someSplit).isPolytope_cube).add ((zero.line 1).sup (zero.line 0)))
  · change _ ≤ majorant p.1 + R.line.size p
    rw [R.size_line]; exact add_le_add le_rfl (le_add_of_nonneg_left (R.size_nonneg _))
  · obtain ⟨s, theta, V, most, vertex⟩ := exists_hodge (T.shtukas A₀) (congrFun same 0) (fun j φ m => same ▸ early φ (.inr (mem_iUnion_of_mem j m))) one
    refine ⟨s, c.terms 0 ▸ theta, fun m => ((most m).pull A₀.model.toLine).mono fun p => le_max_of_le_left (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans one.le)) _)⟩
    obtain ⟨ψ, i, e⟩ := vertex p.1
    exact e.trans_le (vertex_le (fun (ψ : G.E) (p : P × ℝ) => -(χ p.1).val ψ) i p)
  have letters : range B.hom = old A.model '' range j := by rw [← range_comp]; exact congrArg _ (funext hom)
  exact ⟨congrArg₂ (fun base letters => { trueFactor H χ c.Θ Λ R (range j) slack A with base, letters }) base letters,
    congrArg₂ (fun base letters => (⟨A₀.model.line, { trueFactor H χ c.Θ Λ R (range j) slack A₀ with base, letters }⟩ : Σ X, Factor X)) base letters⟩

end FormsAsCovers.Summit.Robustness.Whole
