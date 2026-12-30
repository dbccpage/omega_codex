import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.ApproximateAdditivity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Functor.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AmbientComplex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AlmostRegularSubquotient

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift.First

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks Generic ZeroObject
open Language.Thick (coh)
open Transport.Frame (irreg)
open Transport.Frame (points toPoints rowModuleFunctor pointsIso)
open scoped ENNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

theorem solid {R : Type} [Ring R] [BigLength R] {X} {v : (points R).obj X} (z : 𝔤 (R ∙ v) ⊥ = 0) : v = 0 := by
  obtain ⟨f, rfl⟩ := (Frame.small X).surjective v
  have := Functor.Faithful.of_iso (pointsIso R)
  refine (congrArg _ ((points R ⋙ toQuot R).zero_of_map_zero f (zero_of_epi_comp ((toQuot R).map ((toPoints R).app (.of R R))) (((toQuot R).map_comp ..).symm.trans ?_)))).trans (map_zero _)
  refine (ObjectProperty.SerreClassLocalization.map_eq_zero_iff _ (BigLength.null R) _).2 (le_zero_iff.1 (((objectLength_congr (Abelian.imageIsoImage _ ≪≫ ModuleCat.imageIsoRange _)).trans
    (erank_gauge ((toPoints R).app (.of R R) ≫ (points R).map f))).trans_le ((QuaternionForms.Gauge.mono_left _ ?_).trans z.le)))
  rintro _ ⟨x, rfl⟩
  exact Submodule.mem_span_singleton.2 ⟨x, ((Frame.small X).map_smul x f).symm.trans (congrArg (Frame.small X) (congrArg (· ≫ f) ((Frame.small _).symm_apply_apply _).symm))⟩

section

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r K n : ℕ} {𝔹 : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R] {κ : Kind 𝒜} {M V : GrMod 𝒜 (Spaces R)} {a : G} {η : ℝ}

theorem inverts_congr (f : M ⟶ V) (i : IsIso (f.app a)) (j : ∀ y ∈ κ.unit, IsIso (f.app (a - y.g))) : κ.Inverts M a ↔ κ.Inverts V a := forall₂_congr fun y m => by
  have := j y m
  rw [← isIso_comp_right_iff _ (f.app a), f.comm, isIso_comp_left_iff]

theorem abs_defect_sub_le_of_isoError (f : M ⟶ V) (l : ∀ k < r + 2, isoError (f.app ((n + k) • 𝔹.h)) ≤ η) : |koszulHomologyLength₃ 𝔹 M (n • 𝔹.h) - koszulHomologyLength₃ 𝔹 V (n • 𝔹.h)| ≤ 2 ^ (r + 1) * ((r + 2) * η) := by
  grw [abs_koszulHomologyLength_sub_le_sum_isoError f, sum_le_card_nsmul _ _ η fun k m => add_smul n k 𝔹.h ▸ l k (mem_range.1 m)]; simp

end

theorem exists_inside (r P : ℕ) [NeZero r] : ∃ q ≥ P, ∀ (l : Stage r) (M : l.Mod), (∀ y ∈ l.κ.unit, y.g ∈ l.A.nef) → Away _ l.κ M → ∃ (X : l.Cx) (V : l.Mod) (φ : V ⟶ coh 0 X),
    Mono φ ∧ Clean l.A (P • l.h) 0 X.obj ∧ (∀ ⦃a b s⦄, P • l.h - a ∈ l.A.nef → P • l.h - b ∈ l.A.nef → s ∈ l.𝒜 (b - a) →
      rank (V.act a b s) ≤ rank (M.act a b s) ∧ len (V.obj b) - rank (V.act a b s) ≤ len (M.obj b) - rank (M.act a b s)) ∧
    (∀ y ∈ l.κ.unit, ∀ a, P • l.h - a ∈ l.A.nef → kernelLengthOnImage y.g y.x φ a ≤ 0) ∧
    ∀ η, (∀ (T : l.Mod) (i : T ⟶ M), len (T.obj (q • l.h)) = 0 → ∀ n ∈ Icc 1 P, rank (i.app (n • l.h)) ≤ η) → NearCommonModule l.κ l.h P M V η := by
  obtain ⟨q, late, shadow⟩ := exists_shadow r P
  refine ⟨q, late, fun l M small away => ?_⟩
  have nef := l.ample.nef
  let V := (rowModuleFunctor _ _).obj M
  have finite := hasRows_rowModule M
  have unit {y} (o : y ∈ l.κ.unit) {a b} (e : b - y.g = a) : IsIso (V.act a b y.x) := e ▸ have := away b y o; inferInstanceAs (IsIso (((isFinite _).ι ⋙ points _).map (M.act (b - y.g) b y.x)))
  let τ := torsion l.A (q • l.h) V
  have bot {d} (k : d - q • l.h ∈ l.A.nef) : τ.row d = ⊥ := eq_bot_iff.2 fun v i => by simpa using mem_torsion.1 i d k 1 (by rw [sub_self]; exact SetLike.one_mem_graded _)
  obtain ⟨X, f₀, clean, null⟩ := shadow l.toCase l.ample τ.quot fun c _ => ne_top_of_le_ne_top (finite c) (by
    rw [elen_eq_top_bot, elen_eq_top_bot]; exact (QuaternionForms.Gauge.top_bot_quotient ..).trans_le (QuaternionForms.Gauge.anti_right _ bot_le))
  have fin := hasRows_rowModule (coh 0 X)
  let E := (rowModuleFunctor _ _).obj (coh 0 X)
  obtain ⟨f, zero, back⟩ : ∃ f : Shadow V E {c | P • l.h - c ∈ l.A.nef}, (∀ a, τ.row a.1 ≤ (f.app a).hom.ker) ∧
      ∀ a c, ∀ s ∈ l.𝒜 (c - a.1), (f.app a ≫ E.act a c s).hom.ker ≤ (τ.row c).comap (V.act a c s).hom := by
    refine ⟨.comp (.of τ.proj) f₀, fun a v m => (congrArg (f₀.app a) ((Submodule.Quotient.mk_eq_zero _).2 m)).trans (map_zero _), fun a c s m v z => mem_torsion.2 fun d k t o => ?_⟩
    refine solid (le_zero_iff.1 (le_trans (b := 𝔤 (l.c.R ∙ V.act c d t (V.act a c s v)) (τ.row d)) (by rw [bot k]) (le_trans ?_ (null a d (t * s) k).le)))
    rw [← congrArg (𝔤 _) (τ.row d).ker_mkQ, ← QuaternionForms.Gauge.map_bot]
    refine QuaternionForms.Gauge.mono_left _ (Submodule.map_le_iff_le_comap.2 ((Submodule.span_singleton_le_iff_mem ..).2 ⟨τ.proj.app a v, ?_,
      congr($(τ.proj.comm a d (t * s)) v).symm.trans (congrArg (τ.proj.app d) congr($(act_comp V m d t) v))⟩))
    exact congr($(act_comp E m d t) _).trans ((congrArg (E.act c d t) z).trans (map_zero _))
  have sub := (f.gen ⊤).finite_sub fin
  obtain ⟨e, onto, ker⟩ := f.exists_onto
  have epi a := (ModuleCat.epi_iff_surjective _).2 (onto a)
  let φ := spacesMap sub fin (Part.ι _) ≫ (pointRowsModuleIso (coh 0 X)).inv
  have : Mono (spacesMap sub fin (Part.ι _)) := Part.mono_ι ..
  have : Mono φ := mono_comp ..
  have ranks ⦃a b s⦄ (p : P • l.h - a ∈ l.A.nef) (q : P • l.h - b ∈ l.A.nef) (m : s ∈ l.𝒜 (b - a)) : rank ((spaces sub).act a b s) ≤ rank (M.act a b s) ∧
      len ((spaces sub).obj b) - rank ((spaces sub).act a b s) ≤ len (M.obj b) - rank (M.act a b s) := by
    let π (c : {c | P • l.h - c ∈ l.A.nef}) : (spaces finite).obj c.1 ⟶ (spaces sub).obj c.1 := ObjectProperty.homMk ((toQuot _).map (e.app c))
    have (c : {c | P • l.h - c ∈ l.A.nef}) : Epi (π c) := (isFinite _).ι.epi_of_epi_map (inferInstanceAs (Epi ((toQuot _).map (e.app c))))
    have comm : (spaces finite).act a b s ≫ π ⟨b, q⟩ = π ⟨a, p⟩ ≫ (spaces sub).act a b s :=
      ObjectProperty.hom_ext _ (((toQuot _).map_comp ..).symm.trans ((congrArg _ (e.comm ⟨a, p⟩ ⟨b, q⟩ m)).trans ((toQuot _).map_comp ..)))
    have eq : rank ((spaces finite).act a b s) = rank (M.act a b s) := by rw [rank_spaces, Frame.erank_gradedPoints_act, ENNReal.toReal_ofReal (rank_nonneg _)]
    rw [← rank_epi_comp (π ⟨a, p⟩), ← comm, ← eq, show len (M.obj b) = len ((spaces finite).obj b) from len_congr ((GrMod.eval _ _ b).mapIso (pointRowsModuleIso M))]
    exact ⟨rank_comp_le_left .., by linarith [rank_sylvester ((spaces finite).act a b s) (π ⟨b, q⟩), rank_of_epi (π ⟨b, q⟩)]⟩
  have mono {y} (o : y ∈ l.κ.unit) {a b} (p : P • l.h - a ∈ l.A.nef) (eq : a + y.g = b) : len ((spaces sub).obj a) = rank ((spaces sub).act a b y.x) := by
    subst eq
    rw [rank_spaces, Rate.Fast.len_toSpaces, elen_eq_top_bot, erank_gauge, ← QuaternionForms.Gauge.range_add_ker _ ((f.gen ⊤).sub.act a (a + y.g) y.x).hom,
      LinearMap.ker_eq_bot'.2 ((onto ⟨a, p⟩).forall.2 fun v z => Subtype.ext ((ker _ v).trans (zero ⟨a, p⟩ (mem_torsion.2 fun c k t m => ?_))))]
    · simp
    have := unit o (add_sub_cancel_right c y.g)
    refine (map_eq_zero_iff _ ((ModuleCat.mono_iff_injective (V.act c (c + y.g) y.x)).1 inferInstance)).1 (torsion_le (add_sub_right_comm c .. ▸ add_mem k (small y o)) y.mem m
      (Subring.mem_center_iff.1 y.cen.2 t) (back ⟨a, p⟩ _ y.x (by rw [add_sub_cancel_left]; exact y.mem) ?_))
    exact (congrArg (E.act _ _ y.x) (ker _ v)).symm.trans (congr($((f.gen ⊤).ι.comm a (a + y.g) y.x) (e.app ⟨a, p⟩ v)).symm.trans (congrArg Subtype.val z))
  refine ⟨X, _, φ, this, clean, ranks, fun y o a p => by rw [Robustness.Ranks.kernelLengthOnImage, ← φ.comm, rank_comp_mono, rank_of_mono, mono o p rfl, sub_self], fun η k => ?_⟩
  have early {n} (m : n ∈ Icc 1 P) : P • l.h - n • l.h ∈ l.A.nef ∧ ∀ y ∈ l.κ.unit, P • l.h - (n • l.h - y.g) ∈ l.A.nef :=
    have p := nef_sub nef (mem_Icc.1 m).2; ⟨p, fun y o => sub_add (P • l.h) .. ▸ add_mem p (small y o)⟩
  obtain ⟨i, _⟩ := τ.exists_mono finite (pointRowsModuleIso M)
  replace k := k _ i (by rw [Part.len_subquotient_eq, bot (by simp)]; simp)
  simp only [rank_of_mono, Part.len_subquotient_eq] at k
  refine ((Casts.nearCommonModule_of_casts (V := V) (⟨fun _ => finite _, .of (𝟙 _), fun n m => le_trans (by simp [error, Shadow.of, two_mul]) (k n m)⟩)
    (⟨fun _ => finite _, e.mono fun _ ⟨n, m, e⟩ => e.elim (· ▸ (early m).1) fun ⟨y, o, e⟩ => e ▸ (early m).2 y o, fun n m => le_trans ?_ (k n m)⟩)
    (fun n _ y o => by have := unit (b := n • l.h) o rfl; infer_instance) finite sub fun n m =>
      ⟨(inverts_congr (pointRowsModuleIso M).hom inferInstance fun _ _ => inferInstance).1 (away _), fun y o => ?_⟩).symm.iso (pointRowsModuleIso M).symm).symm
  · let a : {c | P • l.h - c ∈ l.A.nef} := ⟨_, (early m).1⟩
    have le : (e.app a).hom.ker ≤ τ.row a := fun v z => by
      simpa using back a a 1 (by rw [sub_self]; exact SetLike.one_mem_graded _) (x := v) (by simpa using! (ker a v).symm.trans (congrArg Subtype.val z))
    have := ENNReal.toReal_mono (Part.finite finite _ ⊥) (QuaternionForms.Gauge.mono_left _ le)
    change error (e.app a) ≤ (𝔤 (τ.row a) ⊥).toReal
    rw [error, ← imageLength_of_epi (e.app a), elen_eq_top_bot, erank_gauge, ← QuaternionForms.Gauge.range_add_ker _ (e.app a).hom]
    grw [ENNReal.toReal_add_le]; linarith
  have := away (n • l.h) y o
  refine isoError_eq_zero_iff.1 (le_antisymm ?_ (isoError_nonneg _))
  rw [isoError_eq]
  linarith [mono o ((early m).2 y o) (sub_add_cancel ..), rank_of_epi (M.act (n • l.h - y.g) (n • l.h) y.x), (ranks ((early m).2 y o) (early m).1 (by rw [sub_sub_cancel]; exact y.mem)).2]

set_option maxHeartbeats 800000 in
theorem eventually_round (r K : ℕ) [NeZero r] : ∀ᶠ N : ℕ in atTop, ∀ (l : Stage r) (𝔹) [Same l.𝔸 𝔹], 𝔹.h = l.h → l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) → (∀ y ∈ l.κ.unit, l.h - y.g ∈ l.A.nef) →
    ∀ {M : l.Mod} {η m : ℝ} {ω : ℝ → ℝ}, Away _ l.κ M → (∀ y ∈ l.κ.kill, ∀ a, M.act a (a + y.g) y.x = 0) → (∀ n ∈ Icc 1 N, koszulHomologyLength₃ 𝔹 M (n • l.h) ≤ η) →
      (∀ c ∈ l.window N, len (M.obj c) ≤ m) → Tendsto ω (𝓝[>] 0) (𝓝 0) → (∀ θ, 0 ≤ ω θ ∧ l.Covers N M θ (ω θ)) →
        ∃ Q : l.Cx, IsNear l.κ l.h K M Q (N * η) ∧ ∀ θ ∈ Set.Icc 0 1, l.κ.gauge l.h θ Q ≤ N * (ω θ + θ * m) := by
  obtain ⟨N₁, sub, l₁⟩ := ((eventually_sub r K).and (eventually_gt_atTop K)).exists
  obtain ⟨b, one, loose⟩ := exists_loose r (N₁ + r + 1)
  obtain ⟨N₂, loose, l₂⟩ := (loose.and (eventually_gt_atTop (N₁ + b + 3 * (r + 1)))).exists
  obtain ⟨q, l₃, inside⟩ := exists_inside r (N₂ + 1)
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [eventually_ge_atTop q, large (2 * N₁ * (N₂ * (3 * (r + 1)))), large ((r + 2) ^ q + 2 * (N₁ * (1 + 2 * (2 ^ (r + 1) * ((r + 2) * (r + 2) ^ q)))))] with
    N l₄ l₅ l₆ l 𝔹 _ eq small tiny M η m ω away kill near bound lim thick
  have nef := l.ample.nef
  replace near {n} (o : 1 ≤ n ∧ n ≤ N) := near n (mem_Icc.2 o)
  have η0 := koszulHomologyLength_nonneg₂.trans (near (n := 1) (by omega))
  have m0 := (len_nonneg _).trans (bound _ (nsmul_between (n := 1) nef (mem_Icc.2 (by omega))))
  have less {n : ℕ} (o : 0 < n ∧ n ≤ N) : l.κ.Small l.A ((n : ℝ)⁻¹ • l.h) := small.mono nef (inv_anti₀ (mod_cast o.1) (mod_cast o.2))
  obtain ⟨X, V, φ, _, clean, ranks, unit, roof⟩ := inside l M small.2 away
  replace roof := roof ((r + 2) ^ q * η) fun T i z n o => by
    have k (j) : ∀ n ≥ 1, n + j = q → rank (i.app (n • l.h)) ≤ (r + 2) ^ j * η := by
      induction j with
      | zero => rintro n - rfl; exact (rank_le_src _).trans (z.trans_le (by positivity))
      | succ j ih =>
        intro n o e
        grw [rank_earlier (𝔸 := 𝔹) i, eq, ← succ_nsmul, ih _ (by omega) (by omega), near (by omega), pow_succ]
        nlinarith only [η0, one_le_pow₀ (n := j) (a := (r + 2 : ℝ)) (by norm_cast; omega)]
    rw [mem_Icc] at o
    grw [k (q - n) n o.1 (by omega), pow_le_pow_right₀ (by norm_cast; omega) (q.sub_le n)]
  have wide {c} (o : c ∈ between l.A l.h (N₂ + 1)) : c ∈ l.window N := between_mono nef (by omega) o
  have size {c} (o : c ∈ between l.A l.h (N₂ + 1)) : len (V.obj c) ≤ m := le_trans (by simpa using (ranks o.2 o.2 (zero_mem _)).2) (bound c (wide o))
  obtain ⟨F, Z, j, u, neg, iso, dead, inv, gauge⟩ := loose l (less (by omega)) tiny φ (clean.mono (nef_sub nef)) (fun n o => by
    rw [mem_Icc] at o
    obtain ⟨_, _, _, k⟩ := roof
    refine ⟨fun y i => have := (k n (mem_Icc.2 (by omega))).1.2.2 y i; inferInstance, fun y i => rank_eq_zero_iff.1 (le_antisymm ?_ (rank_nonneg _))⟩
    have dom : Dom l.A l.h y.g := one_smul ℝ l.h ▸ (small.1 y i).of_le nef (Nat.cast_inv_le_one N)
    simpa [kill y i] using (ranks (s := y.x) (a := n • l.h) (b := n • l.h + y.g) (nef_sub nef) (by convert add_mem (nef_sub nef o.2) dom.2 using 1; module)
      (by rw [add_sub_cancel_left]; exact y.mem)).1) fun y o => unit y o _ (nef_sub nef)
  replace gauge (θ) (o : θ ∈ Set.Icc 0 1) : l.κ.gauge l.h θ F ≤ N₂ * (3 * (r + 1)) * (ω θ + θ * m) := by
    have := o.1; have := (thick θ).1
    refine (gauge (m := m) (η := (r + 1) * (ω θ + 2 * θ * m)) (fun n o => size (nsmul_between nef (Icc_subset_Icc_right N₂.le_succ o))) o (by positivity) fun s u d => ?_).trans
      (by linarith only [show (0 : ℝ) ≤ N₂ * (2 * (r + 1) * ω θ + r * θ * m) by positivity])
    have key (δ) (p : δ ∈ Set.Ioc 0 1) (le : θ ≤ δ) : kernelLengthOnImage (θ • l.h) s φ (b • l.h) ≤ (r + 1) * (ω θ + 2 * δ * m) := by
      have dom := (Dom.refl (l.A.nef.smul_mem o.1 nef)).of_le nef le
      have mem {k : ℕ} (o : k * δ ≤ 1) : (b + 2) • l.h + k • θ • l.h ∈ between l.A l.h (N₂ + 1) := mem_between (dom_nsmul nef dom o)
      refine kernelLengthOnImage_le (f := 0) l.ample φ (clean.mono (nef_sub nef)) p.1 p.2 dom (fun k o => ⟨le_rfl, (add_zero _).trans_le (size (mem o))⟩) fun k o => ?_
      have x := mem (k := k) (by push_cast at o; linarith only [o, p.1]); have y := mem o
      rw [succ_nsmul _ k, ← add_assoc] at y
      dsimp only [Pi.zero_apply]
      linarith only [(ranks x.2 y.2 (by rwa [add_sub_cancel_left])).2, (thick θ).2 s u d _ (wide x) (wide y)]
    obtain rfl | p := o.1.eq_or_lt
    · exact ge_of_tendsto (x := 𝓝[>] 0) (Continuous.continuousWithinAt (f := fun δ : ℝ => (r + 1) * (ω 0 + 2 * δ * m)) (by fun_prop))
        (mem_of_superset (Ioc_mem_nhdsGT one_pos) fun δ p => key δ p p.1.le)
    exact key θ ⟨p, o.2⟩ le_rfl
  have has : l.κ.Has l.h F := ⟨squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (mem_of_superset (Icc_mem_nhdsGT one_pos) fun θ o =>
    (le_add_of_nonneg_right (mul_nonneg o.1 (size_nonneg ..))).trans (gauge θ o)) (by simpa using (lim.add ((tendsto_id'.2 nhdsWithin_le_nhds).mul_const m)).const_mul _), dead, inv⟩
  have image {c} (o : (N₁ + r + 1) • l.h - c ∈ l.A.nef) : IsIso ((factorThruImage u).app c) :=
    have := (iso c o).2; have : Mono ((factorThruImage u).app c) := mono_of_mono_fac (GrMod.congr_app (image.fac u) c); isIso_of_mono_of_epi _
  have both {V} (f : Z ⟶ V) (i : ∀ {c}, (N₁ + r + 1) • l.h - c ∈ l.A.nef → IsIso (f.app c)) {n} (o : n ∈ Icc 1 (N₁ + r + 1)) :
      (l.κ.Inverts Z (n • l.h) ↔ l.κ.Inverts V (n • l.h)) ∧ isoError (f.app (n • l.h)) ≤ 0 :=
    have p := nef_sub nef (mem_Icc.1 o).2
    ⟨inverts_congr f (i p) fun y o => i (sub_add ((N₁ + r + 1) • l.h) .. ▸ add_mem p (small.2 y o)), (isoError_eq_zero_iff.2 (i p)).le⟩
  have cut {V : l.Mod} {a b x} (k : NearCommonModule l.κ l.h b M V x) (le : a ≤ b) : NearCommonModule l.κ l.h a M V x := let ⟨_, u, v, p⟩ := k; ⟨_, u, v, fun n m => p n (Icc_subset_Icc_right le m)⟩
  have inverts {V : l.Mod} {a x n} (k : NearCommonModule l.κ l.h a M V x) (o : n ∈ Icc 1 a) : l.κ.Inverts V (n • l.h) := let ⟨_, _, _, p⟩ := k; (p n o).1.2.2
  replace roof := cut (a := N₁ + r + 1) roof (by omega)
  replace roof := roof.pull j fun n o => (both j (iso _ · |>.1) o).imp_left (·.2 (inverts roof o))
  replace roof := roof.push (factorThruImage u) fun n o => (both _ image o).imp_left (·.1 (inverts roof o))
  rw [add_zero, add_zero] at roof
  obtain ⟨Q, k, below⟩ := sub l 𝔹 eq (less (by omega)) (η := (1 + 2 * (2 ^ (r + 1) * ((r + 2) * (r + 2) ^ q))) * η) (Limits.image.ι u) has fun n o => by
    rw [mem_Icc] at o
    refine ⟨neg (nef_sub nef), inverts roof (mem_Icc.2 (by omega)), ?_⟩
    have le := near (n := n) (by omega)
    rw [← eq] at roof le ⊢
    obtain ⟨_, u, v, p⟩ := roof
    linarith only [le, (abs_le.1 (abs_defect_sub_le_of_isoError (n := n) u fun k _ => (p _ (mem_Icc.2 (by omega))).2.1)).2, (abs_le.1 (abs_defect_sub_le_of_isoError (n := n) v fun k _ => (p _ (mem_Icc.2 (by omega))).2.2)).1]
  refine ⟨Q, ⟨k.has, ((cut roof (by omega)).trans k.roof).mono (by grw [← l₆]; linarith only), fun n o => (k.irreg n o).trans ?_⟩, fun θ o => ?_⟩
  · grw [← l₆, ← mul_assoc]; gcongr ?_ * _; rw [two_mul (N₁ * _ : ℝ), ← add_assoc]; exact le_add_of_nonneg_left (by positivity)
  have := o.1; have := (thick θ).1
  grw [Kind.gauge_below o nef below, gauge θ o, ← l₅]; linarith only

end FormsAsCovers.Summit.Prime.Lift.First
