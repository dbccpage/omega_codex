import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.DefinableFromHeart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.PenultimateRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.PencilExactness

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans.Scene
open CategoryTheory RamanujanBound Grand.Limit Products.Lat Products.Lat.Stage Topology Products.Union Real Finset FormsAsCovers.Hall.Angles
open Filter hiding principal map comap
open HeartRankSequence.Space (Wide IsMap push pull)
open Order.Ideal (principal principal_le_iff)
variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {x : F.Axis} {g e : Point} {u : ℚ≥0} {β : ℝ}
  {p : RowRelationData W x} {I J I' J' : W.Part} (S : Scene p u β) {𝒟 : Family W} (fits : p.Fits 𝒟) (a : p.Place g)

theorem excess_sup_bot_span (g e I J) : exc g (I ⊔ 𝒟.bot) (𝒟.span e J) = exc g I (𝒟.span e J) := by
  rw [← excess_sup_self₂, sup_assoc, sup_of_le_right (show 𝒟.bot ≤ 𝒟.span e J from le_sup_right), excess_sup_self₂]

theorem limUnder_le {𝒰 : Ultrafilter ι} {f l k : ι → ℝ} {a b} (u : Tendsto l 𝒰 (𝓝 a)) (v : Tendsto k 𝒰 (𝓝 b)) (h : ∀ n, f n ∈ Set.Icc (l n) (k n)) : limUnder 𝒰 f ≤ b := by
  refine le_of_tendsto_of_tendsto' (tendsto_nhds_limUnder (((isCompact_Icc (a := a - 1) (b := b + 1)).ultrafilter_le_nhds' (𝒰.map f) ?_).imp fun _ => And.right)) v (h · |>.2)
  exact ((u.eventually_const_le (sub_one_lt a)).and (v.eventually_le_const (lt_add_one b))).mono fun n m => ⟨m.1.trans (h n).1, (h n).2.trans m.2⟩

theorem fault_quot {Y : X.Over} {M : Y.Mod H} [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] (A N Z : GradedSubmodules M) {κ : Type} [Fintype κ] (a : κ → Deg H) (z) :
    ∑ T, Model.dim (GradedSubmodules.step A N) (a T) - 2 * Model.blockRank (GradedSubmodules.step A N) a a z ∈ Set.Icc (-2 * ∑ T, xs (N.1 (a T)) ⊥) (∑ T, xs (N.1 (a T)) (A.1 _) -
      2 * xs (.map (Model.block (GradedSubmodules.quot Z) a a z) (.pi .univ fun T => (N.1 (a T)).map (Z.1 _).mkQ)) (.pi .univ fun T => (A.1 (a T)).map (Z.1 _).mkQ)) := by
  have e (N : GradedSubmodules M) : Submodule.pi .univ (fun T => (N.1 (a T)).map (Z.1 _).mkQ) = .map (.piMap fun T => (Z.1 (a T)).mkQ) (.pi .univ (N.1 <| a ·)) :=
    SetLike.coe_injective (Set.piMap_image_univ_pi ..).symm
  have k : Model.block (GradedSubmodules.quot Z) a a z ∘ₗ .piMap (fun T => (Z.1 (a T)).mkQ) = .piMap (fun T => (Z.1 (a T)).mkQ) ∘ₗ Model.block M a a z :=
    LinearMap.ext fun v => funext fun U => (Model.block_apply ..).trans ((congrArg (Z.1 (a U)).mkQ (Model.block_apply M a a z v U)).trans (map_sum ..)).symm
  simp only [dim_step, blockRank_step, e]
  refine ⟨?_, by rw [← Submodule.map_comp, k, Submodule.map_comp]; gcongr; exact relLength_map_le₂ ..⟩
  have := relLength_pi₂ (N.1 <| a ·) fun _ => ⊥
  rw [Submodule.pi_univ_bot] at this; rw [relLength_map_left]
  linarith [relLength_mono₂ (le_refl (Submodule.pi .univ (N.1 <| a ·))) (bot_le (a := .comap (Model.block M a a z) (.pi .univ (A.1 <| a ·)))), sum_nonneg (s := univ) fun T _ => relLength_nonneg (N.1 (a T)) (A.1 _)]

include fits

theorem ex_first (h : 𝒟.Def g I) (k : 𝒟.Def g J) : ex ((S.first a).part I) ((S.first a).part J) = exc g I J := (S.first a).ex_part (fits.tame h) (fits.tame k) (fits.mem k)

theorem ex_span (t) (h : I.IsTame g) (k : 𝒟.Def g J) :
    ex ((S.ray a).span t ((S.first a).part I)) ((S.ray a).span t ((S.first a).part J)) = exc (g + x.i.by t) (𝒟.span (x.i.by t) I) (𝒟.span (x.i.by t) J) := by
  have := (S.rowQuotientMap a t).ex_part (J := Stage.span (x.i.by t) J ⊔ principal p.rel) (h.span a.pos _)
    (frequently_sup ((fits.tame k).span a.pos _) (frequently_principal (p := (·.IsTame _)) (p.tame (a.add (x.i.by t)).has)) (·.sup · (a.pos.add _))) (principal_le_iff.1 le_sup_right)
  rw [(S.rowQuotientMap a t).gc.l_sup, sup_of_le_left ((image_principal ..).trans_le (principal_le_iff.2 ((Over.sub_eq_bot _ S.le).symm ▸ Order.Ideal.bot_mem _)))] at this
  rw [span_part, span_part, this, Family.span.eq_1 _ _ I, excess_sup_bot_span]
  exact ((Sits.of_le le_rfl).excess_le_excess₂ ((Sits.of_le le_sup_left).sup_le ((fits.span _ k.has).mono le_rfl (le_sup_of_le_left (span_mono _ (k.bot_le fits.fine)))))).antisymm
    (excess_mono₂ le_rfl (sup_le_sup_left (principal_le_iff.2 fits.le) _) _)

theorem defect_eq (b : p.Place (g + e)) {f : W.Endo e} (op : 𝒟.Op f) (h) (hI : 𝒟.Def g I) (hJ : 𝒟.Def g J) (hI' : 𝒟.Def (g + e) I') (hJ' : 𝒟.Def (g + e) J') (le : I ≤ J)
    (l : f.map I ≤ I') (k : f.map J ≤ J') (t) :
    (S.hom a b f (fits.op op) h).defect t ((S.first a).part I) ((S.first a).part J) ((S.first b).part I') ((S.first b).part J') = 𝒟.defect f g (x.i.by t) I J I' J' := by
  have into {I I'} (l : f.map I ≤ I') : f.map (𝒟.span (x.i.by t) I) ≤ 𝒟.span (x.i.by t) I' := le_sup_left.trans ((fits.fine.span_map op ..).ge.trans (𝒟.span_mono _ l))
  have z : x.i.by t .slow = 0 := Pi.single_eq_of_ne' fits.ne _
  have := (hJ.span fits.fine z).excess_map_eq_comap_of_def fits.fine (add_right_comm g e _ ▸ hI'.span fits.fine z) f
  rw [Ray.Hom.defect, ← Ray.Hom.span_map, (S.first a).map_part (S.first b) f h fun _ => rfl, S.ex_span fits a t (fits.tame hJ) hI, S.ex_span fits b t (fits.tame hJ') hI',
    S.ex_span fits b t ((fits.tame hJ).map a.pos f) hI', fits.fine.span_map op, excess_sup_bot_span, add_right_comm g e, Family.defect, excess_eq_size_sub_size_of_le (𝒟.span_mono _ le),
    excess_eq_size_sub_size_of_le (le_inf (𝒟.span_mono _ le) (f.gc.le_u (into l)))]
  have sum := excess_sup_left₂ (g + x.i.by t + e) (𝒟.span (x.i.by t) J') (f.map (𝒟.span (x.i.by t) J)) (𝒟.span (x.i.by t) I')
  rw [sup_of_le_left (into k)] at sum; rw [excess_eq_size_sub_size_inf (g + x.i.by t)] at this; linarith

theorem le_kernel (h : 𝒟.Def g I) (k : 𝒟.Def g J) : ex ((S.first a).part J ⊓ (S.ray a).close ((S.first a).part I)) ((S.first a).part I) ≤ 𝒟.kernel g (x.i.by u) I J := le_ciInf fun s => by
  suffices 𝒟.Def g (J ⊓ s.inf (·.endo.comap (𝒟.span (x.i.by u) I))) ∧
    (S.first a).part J ⊓ (S.ray a).close ((S.first a).part I) ≲ (S.first a).part (J ⊓ s.inf (·.endo.comap (𝒟.span (x.i.by u) I))) from
      (this.2.ex_le .rfl).trans (S.ex_first fits a this.1 h).le
  induction s using Finset.cons_induction with
  | empty => rw [inf_empty, inf_top_eq]; exact ⟨k, .of_le inf_le_left⟩
  | cons z s _ ih =>
    rw [inf_cons, inf_comm (z.endo.comap _), ← inf_assoc]
    generalize J ⊓ _ = M at ih
    have slow : x.i.by u .slow = 0 := Pi.single_eq_of_ne' fits.ne _
    have span := h.span fits.fine slow; have meet := ih.1.inf (.comap slow (fits.fine.scalar z) h.has span)
    have e := (S.first a).map_part (S.rowQuotientMap a ⊤) (φ := (S.ray a).act ⊤ z) z.endo (fun _ => rfl) fun _ => rfl
    refine ⟨meet, (ih.2.le_inf (z := HeartRankSequence.Space.comap (Q := (S.ray a).row ⊤) ((S.ray a).act ⊤ z) ((S.rowQuotientMap a ⊤).part (𝒟.span (x.i.by u) I))) ((HeartRankSequence.Space.ex_map ..).ge.trans
      (((S.ray a).span_close _).1.mono (le_iSup_of_le z ((Union.gc (HeartRankSequence.Space.gc _)).monotone_l inf_le_right)) ((S.span_part ..).trans_le (Over.mono _ le_sup_left))))).trans ?_⟩
    have one := (S.rowQuotientMap a ⊤).ex_part ((fits.tame ih.1).map a.pos z.endo) (fits.tame span) (fits.mem span); have two := S.ex_first fits a ih.1 meet
    rw [← e, HeartRankSequence.Space.ex_map, ex_eq] at one; rw [ex_of_le (Over.mono _ inf_le_left), excess_eq_size_sub_size_of_le inf_le_left] at two
    rw [Within, ex_of_le (le_inf (Over.mono _ inf_le_left) ((Union.gc (HeartRankSequence.Space.gc _)).le_u ((e _).trans_le (Over.mono _ (z.endo.gc.l_le inf_le_right)))))]
    linarith [one.trans ((z.scalar_excess_map_eq_comap ..).trans (excess_eq_size_sub_size_inf ..))]

theorem fault_le (h : 𝒟.Def g I) (k : 𝒟.Def g J) (le : I ≤ J) {θ t : ℚ≥0} (pos : 0 < θ) (row : Finset (Fin (x.r + 1)) → S.rowRankSequence.Row) (eq : ∀ T, (row T).1 = t + #T * θ) (A N : W.Sub)
    (exact : a.a = F.deg g) : fault (W.vertex x θ) (g + x.i.by t) A N ≤ ∑ T, ((S.ray a).err (row T) ((S.first a).part I) ((S.first a).part J) +
      3 * (gap (g + x.i.by (row T)) (principal A) (𝒟.span (x.i.by (row T)) I) + gap (g + x.i.by (row T)) (principal N) (𝒟.span (x.i.by (row T)) J))) := by
  let z (n j) := (W.Y n).all.cen (F.deg (x.i.by θ) n) ((W.vertex x θ j).1 n)
  let o (T) := S.rowQuotientMap a (row T)
  have rows (T) : (a.add (x.i.by (row T))).a = F.deg (g + x.i.by (row T)) := funext fun n => by simp [exact, F.deg_add]
  have main := (S.ray a).fault (t := row) (fun T U n => (GradedSubmodules.quot (S.Z n)).act _ _ (Koszul.coef (z n) U T).1) (fun n => by
    obtain ⟨δ, comm, half⟩ := (S.view n).koszul (g := (p.c * row · |>.1)) (t := p.c * t) (p.spanning n pos) fun T => by simp [eq]; ring
    refine ⟨δ, fun T U => ?_, half⟩
    refine ((reassoc_of% (S.view n).scalar_eq _ ((a.add (x.i.by (row T))).row n) ((a.add (x.i.by (row U))).row n)) _).trans (.trans (_ ≫= ?_) (Category.assoc ..).symm)
    exact ((CommSq.vert_inv (g := S.twist a (row T) n) (h := S.twist a (row U) n) ⟨comm ..⟩).map _).w)
    (isWide fits h a) (isWide fits k a) (Over.mono _ le) (o · |>.sub A) (o · |>.sub N)
  refine (limUnder_le ((tendsto_finsetSum univ fun T _ => tendsto_excess₂ (g + x.i.by (row T)) N ⊥).const_mul (-2)) ((tendsto_finsetSum univ fun T _ => tendsto_excess₂ (g + x.i.by (row T)) N A).sub
    ((HeartRankSequence.Space.tendsto_ex (push (HeartRankSequence.Space.block (P := ((S.ray a).row <| row ·)) fun T U n => (GradedSubmodules.quot (S.Z n)).act _ _ (Koszul.coef (z n) U T).1) (.pi (o · |>.sub N)))
      (.pi (o · |>.sub A))).const_mul 2)) fun n => ?_).trans ?_
  · obtain ⟨l, r⟩ := fault_quot (A n) (N n) (S.Z n) (fun T => (a.add (x.i.by (row T))).a n) fun U T => (Koszul.coef (z n) U T).1
    refine Set.mem_of_eq_of_mem (congrArg (fun a => (∑ T, Model.dim (GradedSubmodules.step (A n) (N n)) (a T) - 2 * Model.blockRank (GradedSubmodules.step (A n) (N n)) a a fun U T => (Koszul.coef (z n) U T).1) / W.unit n)
      (funext fun T => .trans (by rw [add_assoc, ← Pi.single_nsmul, ← Pi.single_add, eq, nsmul_eq_mul]) (congrFun (rows T) n).symm)) ?_
    simp only [← rows, term_eq, HeartRankSequence.Space.term, div_div_div_cancel_right₀ (S.pos n).ne', ← sum_div, ← mul_div_assoc, ← sub_div]
    refine ⟨div_le_div_of_nonneg_right l (W.pos n).le, div_le_div_of_nonneg_right (r.trans_eq ?_) (W.pos n).le⟩
    congr 3; refine congrArg (Submodule.map · _) (LinearMap.ext fun v => funext fun U => (Model.block_apply ..).trans ?_)
    simp [HeartRankSequence.Space.block]
  have each (T) : exc (g + x.i.by (row T)) (principal N) (principal A) + (2 * (ex (principal ((o T).sub A)) ((S.ray a).span _ ((S.first a).part I)) +
      ex ((S.ray a).span _ ((S.first a).part I)) (principal ((o T).sub A))) + 3 * (ex (principal ((o T).sub N)) ((S.ray a).span _ ((S.first a).part J)) +
      ex ((S.ray a).span _ ((S.first a).part J)) (principal ((o T).sub N)))) ≤ ex ((o T).sub N) ((o T).sub A) +
      3 * (gap (g + x.i.by (row T)) (principal A) (𝒟.span (x.i.by (row T)) I) + gap (g + x.i.by (row T)) (principal N) (𝒟.span (x.i.by (row T)) J)) := by
    have near {I} (h : 𝒟.Def g I) (A) := add_le_add (((o T).ex_le (rows T) (principal A) (Stage.span (x.i.by (row T)) I)).trans
      ((Sits.of_le le_rfl).excess_le_excess₂ ((Sits.of_le le_rfl).sup_le ((fits.span _ h.has).mono le_rfl (span_mono _ (h.bot_le fits.fine))))))
      (((o T).ex_le (rows T) (Stage.span (x.i.by (row T)) I) (principal A)).trans (excess_mono₂ (le_sup_left (b := 𝒟.bot)) le_rfl _))
    have u := near h A; have v := near k N
    rw [← span_part, Over.part, image_principal] at u v
    have w := excess_triangle₃ (g + x.i.by (row T)) (principal N) (principal (A ⊔ p.rel)) (principal A)
    rw [← tendsto_nhds_unique (rows T ▸ (o T).tendsto N A) (tendsto_excess₂ (g + x.i.by (row T)) N (A ⊔ p.rel)), Spans.principal_sup, sup_comm, excess_sup_self₂] at w
    unfold gap Family.span
    linarith only [u, v, w, excess_mono₂ (le_sup_of_le_right (a := Stage.span (x.i.by (row T)) I) (b := 𝒟.bot) (principal_le_iff.2 fits.le)) (le_refl (principal A)) (g + x.i.by (row T)),
      excess_nonneg₃ (g + x.i.by (row T)) (principal A) (Stage.span (x.i.by (row T)) I ⊔ 𝒟.bot)]
  replace each := sum_le_sum (s := univ) fun T _ => each T
  rw [sum_add_distrib, sum_add_distrib (f := fun T => ex ((o T).sub N) _)] at each; rw [sum_add_distrib] at main ⊢
  linarith only [each, main]

include S

theorem reg : Nonempty (𝒟.Reg x u (32 / sin β) fun _ => 3 * 2 ^ (x.r + 1)) := by
  classical
  let err {g} (h : 𝒟.Has g) (t I J) := (S.ray (.of (fits.has h))).err t ((S.first _).part I) ((S.first _).part J)
  have pos : 0 < sin β := S.rowRankSequence.sin_pos
  obtain ⟨irr, nonneg, eq⟩ : ∃ irr : Point → ℚ≥0 → W.Part → W.Part → ℝ, (∀ g t I J, 0 ≤ irr g t I J) ∧ ∀ {g t} (h : 𝒟.Has g) (l : t ≤ u) I J, irr g t I J = err h ⟨t, l⟩ I J + err h ⊥ I J :=
    ⟨fun g t I J => if h : 𝒟.Has g ∧ t ≤ u then err h.1 ⟨t, h.2⟩ I J + err h.1 ⊥ I J else 0,
      fun _ _ _ _ => by dsimp only; split; exacts [add_nonneg (Ray.err_nonneg ..) (Ray.err_nonneg ..), le_rfl], fun h l _ _ => dite_eq_left ⟨h, l⟩⟩
  refine ⟨irr, nonneg, fun {g Y t} R l m h => ?_, fun {g e I J I' J' t f} _ op hI hJ hI' hJ' le le' v w l => ?_, fun {g I J θ t η A N} h k le θ0 l near => ?_⟩
  · let a := RowRelationData.Place.of (fits.has (h 0).has)
    have chain (t) := (S.ray a).chain_of t pos.le (by simp) ((S.ray a).torsion t) ((S.first a).mono.comp m) (fun j => isWide fits (h j) a) R
    have top := S.le_kernel fits a (h R) (.top (h 0).has); rw [Over.part_top, top_inf_eq] at top
    simp only [eq (h 0).has l, sum_add_distrib, Function.comp_apply] at chain ⊢
    rw [div_mul_eq_mul_div, le_div_iff₀' pos]
    linarith only [chain ⟨t, l⟩, chain ⊥, top, sum_le_sum (s := range R) fun j _ => S.le_kernel fits a (h j) (h (j + 1))]
  · obtain ⟨a, c⟩ := exists_places (fits.has hI.has) fun _ : Unit => f.near
    let b := a.move f.near (c ())
    have into {I I'} (l : f.map I ≤ I') := ((S.first a).map_part (S.first b) (φ := (S.hom a b f (fits.op op) fun _ => rfl).φ) f (fun _ => rfl) (fun _ => rfl) I).trans_le (Over.mono _ l)
    have main := Ray.Hom.compare _ (isWide fits hI a) (isWide fits hJ a) (isWide fits hI' b) (isWide fits hJ' b) (Over.mono _ le) (Over.mono _ le') (into v) (into w) ⟨t, l⟩
    simp only [S.defect_eq fits a b op _ hI hJ hI' hJ' le v w] at main
    have one := S.err_eq a (.of a.has) (isWide fits hI) (isWide fits hJ) (fits.tame hI) (fits.tame hJ)
    have two := S.err_eq b (.of b.has) (isWide fits hI') (isWide fits hJ') (fits.tame hI') (fits.tame hJ')
    rw [one, one, two, two, show x.i.by (⊥ : S.rowRankSequence.Row).1 = 0 from Pi.single_zero _] at main
    rw [div_mul_eq_mul_div, le_div_iff₀' pos]
    refine le_trans (by rwa [eq hI.has l, eq hI'.has l]) (mul_le_mul_of_nonneg_right (b := 8) (by norm_num) ?_)
    unfold Family.defect; repeat' with_reducible first | apply add_nonneg | apply excess_nonneg₃ | apply nonneg
  have card (T : Finset (Fin (x.r + 1))) : #T ≤ x.r + 1 := T.card_le_univ.trans_eq (by simp)
  have row (T : Finset (Fin (x.r + 1))) : t + #T * θ ≤ u := le_trans (by gcongr; exact mod_cast card T) l
  refine (S.fault_le fits (.of (fits.has h.has)) h k le θ0 (⟨_, row ·⟩) (fun _ => rfl) A N rfl).trans
    ((sum_le_card_nsmul _ _ (3 * (∑ j ∈ range (x.r + 2), irr g (t + j * θ) I J + η)) fun T _ => ?_).trans_eq (by simp; ring))
  linarith only [near _ (card T), eq h.has (row T) I J, show 0 ≤ err h.has ⊥ I J from Ray.err_nonneg .., nonneg g (t + #T * θ) I J,
    single_le_sum (f := fun j : ℕ => irr g (t + j * θ) I J) (fun _ _ => nonneg ..) (mem_range.2 (Nat.lt_succ_of_le (card T)))]

theorem small_chain_kernels {μ γ : ℝ} (one : 1 ≤ u) (drops : ∀ n, Drops (S.S n).τ p.K (p.c * (1 : ℚ≥0)) β) (near : 2 * Regular.speed d p.K * ((p.c * u : ℚ) - (p.c * (1 : ℚ≥0) : ℚ)) ≤ γ)
    (m : γ ∈ Set.Ioc 0 (sin β / 2)) (small : 24 * γ ≤ sin β * μ) : 𝒟.HasSmallChainKernels x.i μ u (2 / μ) := fun g Y e R mono hY top lasts => le_of_small (4 * R) fun η η0 => by
  have pos : 0 < sin β := S.rowRankSequence.sin_pos
  have γ0 := m.1
  have μ0 : 0 < μ := pos_of_mul_pos_right (by linarith [m.1]) pos.le
  have this (j) : ∃ N, 𝒟.Def g N ∧ Y j ≤ N ∧ N ≤ Y (j + 1) ∧ 𝒟.kernel g (x.i.by u) N (Y (j + 1)) ≤ 2 * η ∧
      exc (g + x.i.by u) (𝒟.span (x.i.by u) N) (𝒟.span (x.i.by u) (Y j)) ≤ γ * (exc g N (Y j) + 2 * η) := by
    let f (N : {N // 𝒟.Def g N ∧ Y j ≤ N ∧ N ≤ Y (j + 1)}) := (𝒟.span (x.i.by u) N).size (g + x.i.by u) - γ * N.1.size g
    let _ : Inhabited {N // 𝒟.Def g N ∧ Y j ≤ N ∧ N ≤ Y (j + 1)} := ⟨_, hY j, le_rfl, mono j.le_succ⟩
    have low := ciInf_le (f := f) ⟨_, Set.forall_mem_range.2 fun N => sub_le_sub (size_mono _ bot_le) (mul_le_mul_of_nonneg_left (size_mono g le_top) m.1.le)⟩
    obtain ⟨⟨N, h, a, b⟩, best⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ N, f N) (mul_pos m.1 η0))
    obtain ⟨K, k, a', b', ⟨big, -⟩, dies⟩ := h.exists_kernel fits.fine (e := x.i.by u) (hY _) b (Pi.single_eq_of_ne' fits.ne _) (mul_pos m.1 η0)
    rw [excess_eq_size_sub_size_of_le a'] at big; rw [excess_eq_size_sub_size_of_le (𝒟.span_mono _ a')] at dies
    refine ⟨N, h, a, b, le_of_mul_le_mul_left (by linear_combination γ * big + dies + best.le + low ⟨K, k, a.trans a', b'⟩) m.1, ?_⟩
    rw [excess_eq_size_sub_size_of_le a, excess_eq_size_sub_size_of_le (𝒟.span_mono _ a)]; linarith only [best, low ⟨_, hY j, le_rfl, mono j.le_succ⟩, mul_pos m.1 η0]
  choose N hN v w ker dies using this
  let a := RowRelationData.Place.of (fits.has (hY 0).has)
  have main := (S.ray a).vanishingSubmodule (t := ⟨1, one⟩) drops near ⟨m.1.le, m.2⟩ (fun j => isWide fits (hY j) a) (fun j => isWide fits (hN j) a) (Over.mono _ <| v ·) (Over.mono _ <| w ·)
    (top ▸ Over.part_top _) (η := 2 * η) (by positivity) (fun j => (S.le_kernel fits a (hN j) (hY _)).trans (ker j)) fun j => by
      rw [S.ex_span fits a _ (fits.tame (hN j)) (hY j), S.ex_first fits a (hN j) (hY j)]; exact dies j
  simp only [S.ex_span fits a _ (fits.tame (hN _)) (hY _), S.ex_first fits a (hN _) (hY _)] at main
  have each (j) : 𝒟.kernel g (x.i.by u) (Y j) (Y (j + 1)) ≤ exc g (N j) (Y j) + 2 * η := by
    grw [← ker j]; refine sub_le_iff_le_add'.1 (le_ciInf fun s => sub_le_iff_le_add.2 ((𝒟.kernel_le g _ _ s).trans ((excess_triangle₃ g _ (N j) _).trans (add_le_add ?_ le_rfl))))
    exact excess_mono₂ (inf_le_inf_left _ (inf_mono_fun fun z _ => z.endo.gc.monotone_u (𝒟.span_mono _ (v j)))) le_rfl _
  have last := sum_le_sum fun j m => lasts j (mem_range.1 m) (hN j) (v j) (w j)
  grw [sum_le_sum fun j _ => each j]
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at main last ⊢
  have nonneg := sum_nonneg (s := range R) fun j _ => excess_nonneg₃ g (N j) (Y j)
  rw [← sub_le_iff_le_add, div_mul_eq_mul_div, le_div_iff₀ μ0]
  exact le_of_mul_le_mul_left (by linear_combination 2 * main + 2 * sin β * last + (∑ j ∈ range R, exc g (N j) (Y j) + R * (2 * η)) * small) pos

end FormsAsCovers.Summit.Products.Spans.Scene
