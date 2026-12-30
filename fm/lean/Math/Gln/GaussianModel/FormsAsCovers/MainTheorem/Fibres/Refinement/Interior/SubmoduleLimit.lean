import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Interior.QuotientRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.DensityMeasure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.TautQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.CoordinateForms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.Charts

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Filter Topology Products Products.Rough Finset
open Grand.Limit (Divisors IsConvex)
open Transport (Dom IsAmple cost cost_twist_constant_pos)
open Language.Thick (coh)
open Prime.Split (len_sq rank_sq)
open scoped NNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {E : Y.Sheaf H} {L : Model.Over.Flat fun _ => E.M} {J : Site ↪ Site}
  {U V : GradedSubmodules E.M} {a h l o : Deg H} {α β : Type} [Fintype α] [Fintype β]

open Summit.Generic (matrix)
open Strong (thicks)
open Model.Over hiding Flat

variable (Y H J) in
abbrev moverSelfMap : Y.all.Map Y.all H H := ⟨.id _, mover Y J, mover_mem J⟩

theorem mover_center (J) (z : Subring.center Y.Ring) : mover Y J z = z := let ⟨γ, e⟩ := exists_mover J z.1; e.trans (Prime.Yoneda.smul_center γ z)

theorem coef_sec {y : Fin (d + 1) → Subring.center Y.Ring} (mem : ∀ j, (y j).1 ∈ Y.all.sec h) (A B) : (Koszul.coef y B A).1 ∈ Y.all.sec ↑(#B • h - #A • h) := by
  rw [Koszul.coef, AddSubmonoidClass.coe_finsetSum]; exact sum_mem (coef_term mem B A)

theorem moved_lim {b x} (k : x ∈ Y.all.deg H (b - a)) (v) : ((moved J L).act a b x).hom (L.lim a v) = L.lim b fun q => (E.M.act a b ((moverSelfMap Y H J).alg x)).hom (v q) := by
  obtain ⟨s, m, rfl⟩ := Tests.Filtration.exists_of k
  rw [moved_act J L m (add_sub_cancel ..), (moverSelfMap Y H J).alg_of m]
  exact Free.act_lim L (s := fun _ => mover Y J s) (fun _ => mover_mem J m) (steady_mem (mover_mem J m)) v

variable (J L U) in
def lift : GradedSubmodules (moved J L) := ⟨fun a => {
    carrier := {x | ∃ v, (∀ q, v q ∈ U.1 a) ∧ L.lim a v = x}
    zero_mem' := ⟨0, fun _ => zero_mem _, map_zero _⟩
    add_mem' := fun ⟨v, a, x⟩ ⟨w, b, y⟩ => ⟨v + w, fun q => add_mem (a q) (b q), x ▸ y ▸ map_add ..⟩
    smul_mem' := by
      rintro ⟨c⟩ _ ⟨v, m, rfl⟩
      obtain ⟨c, rfl⟩ := mk₃_surjective c
      exact ⟨_, fun q => Submodule.smul_mem _ _ (m q), L.lim_smul c v⟩ }, by
  rintro a b x _ ⟨v, m, rfl⟩
  refine ⟨_, fun q => GradedSubmodules.act_mem U (m q) b _, (moved_lim (J := J) (DirectSum.decompose (Y.all.deg H) x (b - a)).2 v).symm.trans ?_⟩
  exact congr($(GrMod.restrict_act _ _ (leftMap Y H J).alg_mem L.wide (DirectSum.decompose (Y.all.deg H) x (b - a)).2).hom (L.lim a v))⟩

variable (big : X.IsBig H) (taut : IsTaut E.M) (fg : ∀ a, (U.1 a).FG)
include big taut fg

theorem fills_lift (a) : (Prime.Ends.plainLim L big taut).Fills (U.1 a) ((lift L J U).1 a) := ⟨fg a, fun _ => .rfl⟩

theorem row_lift : ex ⊤ ((lift L J U).1 a) = ex ⊤ (U.1 a) := have := E.plain.space; (fills_lift big taut fg a).Rk_eq

theorem dim_lift₂ : dm ((lift L J U).1 a) = dm (U.1 a) := by
  have := E.plain.space
  have x := row_lift (L := L) (J := J) (a := a) big taut fg; have z := (Prime.Ends.Lim.fills_bot (A := Prime.Ends.plainLim L big taut) (a := a)).Rk_eq
  rw [ex_of_le le_top, ex_of_le le_top] at x
  exact sub_right_injective (x.trans (congrArg (· - _) z.symm))

theorem ex_lift (fin : ∀ a, (V.1 a).FG) (a : α → Deg H) (b : β → Deg H) {x} (m : ∀ i j, x i j ∈ Y.all.deg H (b j - a i)) :
    ex ((Submodule.pi .univ ((lift L J V).1 <| a ·)).map (matrix (moved J L) a b x)) (.pi .univ ((lift L J U).1 <| b ·)) =
      ex ((Submodule.pi .univ (V.1 <| a ·)).map (matrix E.M a b ((moverSelfMap Y H J).alg <| x · ·))) (.pi .univ (U.1 <| b ·)) := by
  have := E.plain.space
  let A := Prime.Ends.plainLim L big taut
  choose p P s k K using fun j => (fills_lift (L := L) (J := J) big taut fg (b j)).exists_ker
  choose r eq using fun i => Prime.Ends.exists_range_eq (fin (a i))
  choose R t using fun i => A.exists_sends (r i)
  have key {K : Type} [OpField K] {M : α → ModuleCat.{0} Kᵐᵒᵖ} {N : β → ModuleCat.{0} Kᵐᵒᵖ} (r : ∀ i, Module.End Kᵐᵒᵖ (M i)) (p : ∀ j, Module.End Kᵐᵒᵖ (N j)) {V U}
      (f : (∀ i, M i) →ₗ[Kᵐᵒᵖ] ∀ j, N j)
      (x : ∀ i, (r i).range = V i) (y : ∀ j, (p j).ker = U j) : ex ((Submodule.pi .univ V).map f) (.pi .univ U) = dm (LinearMap.piMap p ∘ₗ f ∘ₗ .piMap r).range := by
    rw [LinearMap.range_comp, dm, ex_map (.piMap p), LinearMap.range_comp, ← funext x, ← funext y]
    exact congrArg₂ (ex <| Submodule.map f ·) (SetLike.coe_injective (Set.range_piMap _).symm) (Submodule.ext fun v => Set.mem_univ_pi.trans funext_iff.symm)
  obtain ⟨G, lim, rank⟩ := A.map fun _ => .piMap p ∘ₗ matrix E.M a b ((moverSelfMap Y H J).alg <| x · ·) ∘ₗ .piMap r
  refine (key R P _ (fun i => Submodule.ext fun v => ?_) K).trans (.trans (congrArg (fun f : (∀ i, L.mod.obj (a i)) →ₗ[Y.flat.Cᵐᵒᵖ] ∀ j, L.mod.obj (b j) => dm f.range) (a₂ := G) (LinearMap.ext fun w => ?_))
    ((tendsto_nhds_unique rank tendsto_const_nhds).trans (key r p _ eq k).symm))
  · simpa only [Submodule.map_top, eq] using! ((t i).map Prime.Ends.Lim.fills_top).2 v
  obtain ⟨v, rfl⟩ := Function.Surjective.piMap (A.onto <| a ·) w
  refine funext fun j => .trans ((congrArg (P j) ?_).trans (s j _)) (lim (fun q => (v · q)) j).symm
  exact (LinearMap.sum_apply ..).trans ((sum_congr rfl fun i _ => (congrArg ((moved J L).act (a i) (b j) (x i j)).hom (t i (v i))).trans (moved_lim (m i j) _)).trans
    ((map_sum (L.lim (b j)) ..).symm.trans (congrArg _ (funext fun q => (Finset.sum_apply ..).trans (Eq.symm (by exact LinearMap.sum_apply ..))))))

theorem defect_lift_eq [HasLengths E.M] {y : Fin (d + 1) → Subring.center Y.Ring} (mem : ∀ j, (y j).1 ∈ Y.all.sec h) :
    submoduleKoszulLength (Y.all.cen h <| y ·) h (lift L J U) a = submoduleKoszulLength (Y.all.cen h <| y ·) h U a := by
  have := E.plain.space
  have zero (a) : (lift L J ⊥).1 a = ⊥ := Submodule.ext fun v => ((Prime.Ends.Lim.fills_bot (A := Prime.Ends.plainLim L big taut)).2 v).symm
  have rank := ex_lift (L := L) (J := J) (U := ⊥) big taut (fun _ => Submodule.fg_bot) fg (fun A : Finset _ => a + #A • h) (fun A : Finset _ => a + #A • h)
    (x := fun A B => Y.all.of (#B • h - #A • h) (Koszul.coef y B A).1) fun _ _ => by rw [add_sub_add_left_eq_sub]; exact Tests.Filtration.of_mem ..
  simp only [zero, show ∀ a, (⊥ : GradedSubmodules E.M).1 a = ⊥ from fun _ => rfl, Submodule.pi_univ_bot, (moverSelfMap Y H J).alg_of (coef_sec mem _ _), mover_center, AddMonoidHom.id_apply] at rank
  rw [defect_koszul_rows _ mem fun _ => rfl, defect_koszul_rows _ mem fun _ => rfl]
  exact congrArg₂ (· - 2 * ·) (sum_congr rfl fun _ _ => dim_lift₂ big taut fg) rank

variable [NeZero d] [HasLengths E.M]

omit big taut fg [NeZero d] [HasLengths E.M] in
theorem gauge_mod {K : Type} [OpField K] {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] (V U : Summit.Generic.Part M) (a : α → Deg H) (b : β → Deg H) {s}
    (m : ∀ i j, s i j ∈ Y.all.deg H (b j - a i)) :
    Grand.ParametrisedFamilies.gauge _ (matrix (V.mod U) a b s).range ⊥ = .ofReal (ex ((Submodule.pi .univ (V.row <| a ·)).map (matrix M a b s)) (.pi .univ (U.row <| b ·))) := by
  rw [Transport.Frame.gauge_eq, Prime.rank_mod _ _ _ _ m]; exact (ENNReal.ofReal_toReal (Rk.ne_top (M := ∀ j, M.obj (b j)) _ _)).symm

omit big taut fg [NeZero d] [HasLengths E.M] in
theorem mrank_sq_eq_ex_map {K : Type} [OpField K] {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] (V U : GradedSubmodules M) (a : α → Deg H) (b : β → Deg H) {s}
    (m : ∀ i j, s i j ∈ Y.all.deg H (b j - a i)) : mrank a b s (Prime.Split.sq V U) = ex ((Submodule.pi .univ (V.1 <| a ·)).map (matrix M a b s)) (.pi .univ (U.1 <| b ·)) := by
  rw [Prime.Split.sq, Summit.Generic.Part.sp, mrank_spaces, gauge_mod _ _ _ _ m]; exact ENNReal.toReal_ofReal (ex_nonneg ..)

theorem mrank_lift (a : α → Deg H) (b : β → Deg H) {s} (m : ∀ i j, s i j ∈ Y.all.deg H (b j - a i)) :
    .ofReal (mrank a b ((moverSelfMap Y H J).alg <| s · ·) ((Prime.Split.sq ⊤ U).twist o)) =
      Grand.ParametrisedFamilies.gauge _ (matrix ((part (⊤ : GradedSubmodules (moved J L))).mod (part (lift L J U))) (a · + o) (b · + o) s).range ⊥ := by
  have mem (i j) : s i j ∈ Y.all.deg H (b j + o - (a i + o)) := by simpa only [add_sub_add_right_eq_sub] using m i j
  have twist (V : GrMod (Y.all.deg H) (GenericFibreTheory.Rational.Spaces Y.Cᵐᵒᵖ)) (s) : mrank a b s (V.twist o) = mrank (a · + o) (b · + o) s V := rfl
  have := E.plain.space
  have same := ex_lift (L := L) (J := J) (V := ⊤) big taut fg (fun _ => Module.Finite.fg_top) (a · + o) (b · + o) mem
  rw [show lift L J (⊤ : GradedSubmodules E.M) = ⊤ from GradedSubmodules.ext fun _ => top_unique fun x _ => (L.lim_surjective x).imp fun _ => .intro fun _ => trivial] at same
  rw [twist, gauge_mod _ _ _ _ mem, mrank_sq_eq_ex_map _ _ (a · + o) (b · + o) fun i j => (moverSelfMap Y H J).alg_mem _ _ (mem i j), ← same]; rfl

set_option maxHeartbeats 1200000 in
theorem exists_rounded {Q : (Y.all.axes H).Mod Y.Cᵐᵒᵖ} {η ω} {c : ℝ≥0} (pos : 0 < c)
    (near : Summit.Generic.IsNear (thicks Y H) l (Summit.Generic.reach d) ((Prime.Split.sq ⊤ U).twist o) Q (η / c)) (under : (thicks Y H).Under l (ω · / c) Q) :
    ∃ T : Strong.Rounded Y l η ω, T.chi = (c : ℝ) • Q.obj.chi ∧ Mirrors T c (part (⊤ : GradedSubmodules (moved J L))) (part (lift L J U)) o := by
  let φ := moverSelfMap Y H J
  have proper : φ.IsProper := ⟨fun x => (mover_center J x).symm ▸ x.2, let ⟨x, h, m, _⟩ := Y.all.params H.2
    ⟨d + 1, x, m, fun s k => ((FormsAsCovers.Summit.Products.Spans.divides_of_isChart Y h).out .zero s (Lat.sec_of k (by ext; simp [show (Tests.Space.polar H).1 = H.1 from rfl]; ring))).imp fun b ⟨p, e⟩ => ⟨fun i => Lat.sec_of (p i) (by ext; simp [φ, show (Tests.Space.polar H).1 = H.1 from rfl]; ring),
      by simpa only [φ, mover_center, ← Subring.mem_center_iff.1 (x _).2] using e⟩⟩⟩
  obtain ⟨R, e⟩ : ∃ R : (Y.all.axes H).Mod Y.Cᵐᵒᵖ, ∀ j, Nonempty (coh j R ≅ φ.res (coh j Q)) := ⟨_, (Far.Line.coh_direct proper.axes · Q)⟩
  have lens (a j) : len ((coh j R).obj a) = len ((coh j Q).obj a) := len_congr ((GrMod.eval _ _ a).mapIso (e j).some)
  have rows (a) : Tests.Mods.row R a = Tests.Mods.row Q a := (Transport.hasSum_row ..).unique (by simpa only [lens] using Transport.hasSum_row Q a)
  have loss {a b s} (m : s ∈ Y.all.deg H (b - a)) (j) : isoError ((coh j R).act a b s) = isoError ((coh j Q).act a b (φ.alg s)) := by
    have k := congrArg RamanujanBound.rank ((e j).some.hom.comm a b s)
    have iso (a) : IsIso ((e j).some.hom.app a) := ((GrMod.eval _ _ a).mapIso (e j).some).isIso_hom
    rw [rank_comp_mono, rank_epi_comp, GrMod.restrict_act _ _ _ _ m] at k
    simp only [isoError_eq, lens, k]; rfl
  obtain ⟨Z, u, v, roof⟩ := near.roof
  let F := GrMod.restrictF (GenericFibreTheory.Rational.Spaces Y.Cᵐᵒᵖ) _ _ φ.alg_mem
  refine ⟨⟨_, R, _, c, pos, fun θ m => le_trans (add_le_add (Transport.thin_le_of (Transport.thin_nonneg ..) fun s ⟨g, t, sec, inj, same⟩ deg => ?_)
    (by simp only [Transport.size_eq_sum, rows, le_refl])) (under θ m), .reads_of_roof_of_irreg_le (M := φ.res ((Prime.Split.sq ⊤ U).twist o))
      (.iso (e 0).some.symm ⟨F.obj Z, F.map u, F.map v, fun n m => ⟨⟨fun _ m => m.elim, fun _ m => m.elim, fun _ m => m.elim⟩, (roof n m).2⟩⟩)
      fun n m => by rw [Transport.Frame.irreg, rows, lens]; exact near.irreg n m⟩,
    congrArg ((c : ℝ) • ·) (funext fun a => finsum_congr fun j => congrArg _ (by simpa only [Language.Thick.len_coh] using lens a j)), fun _ _ _ _ a b s m => congrArg _ ?_⟩
  · exact le_of_eq_of_le (sum_congr rfl fun n _ => tsum_congr (loss (by simpa))) (Transport.loss_le_thin (U := Transport.injective Y H)
      ⟨g, _, mover_mem J sec, inj.map _, same ▸ (φ.alg_of sec).symm⟩ (φ.alg_mem _ _ deg))
  dsimp only
  rw [gauge_range_eq_rank, mrank_restrict φ.alg φ.alg_mem m]; exact mrank_lift big taut fg (a ·) (b ·) m

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
