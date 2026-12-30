import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.EventualTwists
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.FiniteSpan
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.OddKernel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.RankOnInfiniteModules

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory QuaternionForms Filter Set
open RamanujanBound (GrMod)
open Covers (Cvx)
open Robustness.Link (kos differential)
open Robustness.Exact (off)
open Summit.Generic (Shadow)
open Products.Rough (ex dm HasLengths Finite')
open Prime.Rays (Clear)
open Transport.Frame (rowModuleFunctor)

variable {P K : Type} [Grand.Limit.Divisors P] [GaussianFoundations.Laurent.OpField K] {d n : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b h : Deg H} {C η ε θ : ℝ} {T : Set (Deg H)}

section

variable {M N W : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

theorem RespectsRatios.pull {p f δ U V} (k : RespectsRatios (M := M) (a := a) (b := b) p θ δ f U V) (i : N ⟶ M) : RespectsRatios p θ δ f (U.comap (i.app a).hom) (V.comap (i.app b).hom) := fun c _ _ r =>
  le_trans (Link.gauge_le Rk (i.app c).hom fun v m => by simp only [Submodule.mem_comap, Products.Rough.hom_act] at m ⊢; exact ⟨m, id⟩) (k r)

theorem kos_shadow (f : Shadow M N T) {x : Fin n → Subring.center (Y.all.Alg H)} (deg : ∀ i, (x i).1 ∈ Y.all.deg H h) {δ} (l : ∀ i ≤ n, ∃ m, off Rk (f.app ⟨a + i • h, m⟩).hom ≤ δ) :
    kos Rk N x h a ≤ 2 ^ n * δ + kos Rk M x h a := by
  choose m small using fun U : Finset (Fin n) => l _ (card_finset_fin_le U)
  refine (Link.homology_near Rk (D := differential M x h a) (.piMap fun U => (f.app ⟨_, m U⟩).hom) fun w => funext fun U => ?_).trans ?_
  · refine (congrArg (f.app ⟨_, m U⟩).hom (Products.Whole.diff_apply (M := M) ..)).trans ((map_sum ..).trans
      (.trans (Finset.sum_congr rfl fun i o => (map_zsmul ..).trans (congrArg _ ?_)) (Products.Whole.diff_apply (M := N) ..).symm))
    exact congr($(f.comm ⟨_, m (U.erase i)⟩ ⟨_, m U⟩ (s := x i) (by convert deg i using 2; dsimp only; rw [← Finset.card_erase_add_one o]; module)) (w _))
  rw [← add_assoc, add_comm (Rk ⊤ _)]
  exact add_le_add ((Link.off_pi Rk _).trans ((Finset.sum_le_sum fun U _ => small U).trans_eq (by simp))) le_rfl

theorem exists_shade (g : M ⟶ W) (p : M ⟶ N) (onto : ∀ a ∈ T, Function.Surjective (g.app a).hom) (le : ∀ a, (g.app a).hom.ker ≤ (p.app a).hom.ker) :
    ∃ f : Shadow W N T, ∀ a v, (f.app a).hom ((g.app a).hom v) = (p.app a).hom v := by
  have each (a : T) : ∃ f : W.obj a →ₗ[Kᵐᵒᵖ] N.obj a, ∀ v, f ((g.app a).hom v) = (p.app a).hom v :=
    ⟨Submodule.liftQ _ _ (le a) ∘ₗ ((g.app a).hom.quotKerEquivOfSurjective (onto a a.2)).symm.toLinearMap, fun v => by simp⟩
  choose f val using each
  refine ⟨⟨fun a => ModuleCat.ofHom (f a), fun a b s _ => ModuleCat.hom_ext (LinearMap.ext ((onto a a.2).forall.2 fun v => ?_))⟩, val⟩
  exact (congrArg (f b) (Products.Rough.hom_act g s v).symm).trans ((val b _).trans ((Products.Rough.hom_act p s v).trans (congrArg _ (val a v).symm)))

theorem clear_of_kos {x : Fin (d + 1) → Subring.center Y.Ring} (mem : ∀ i, (x i).1 ∈ Y.all.sec h) (pos : 0 ≤ η) (l : ∀ i < n, kos Rk M (Y.all.cen h <| x ·) h (a + i • h) ≤ .ofReal η)
    (cv : Cvx (b - a)) (near : Cvx (n • h - (d + 1) • (b - a))) : Clear M a b ((d + 2) ^ n * η) := by
  obtain ⟨y, chart, -⟩ := Y.all.params cv
  refine ⟨(Y.all.of (b - a) <| y ·), fun _ => Tests.Filtration.of_mem .., (Rk.mono_left (le_socle (Products.Spans.divides_of_isChart _ chart) near (add_sub_cancel a b))).trans ?_⟩
  rw [ENNReal.ofReal_mul' pos, show ENNReal.ofReal ((d + 2) ^ n) = (d + 2) ^ n by norm_cast]
  clear near chart cv
  induction n generalizing a with
  | zero =>
    rw [zero_smul, socle, add_zero]
    exact (Rk.eq_zero (iInf_le_of_le ⟨1, Y.all.one le_rfl⟩ (by simp [hit, Tests.Filtration.of_one, M.act_one]))).trans_le zero_le
  | succ n ih =>
    replace ih := ih (a := a + h) fun i k => by rw [add_assoc, ← succ_nsmul']; exact l _ (by omega)
    have first : Rk (⨅ i, (hit M a (a + h) (x i)).ker) ⊥ ≤ .ofReal η := by
      simp only [hit, add_sub_cancel_left]; exact (Prime.StrongRankDescent.socle_le_kos (Y.all.cen h <| x ·) (by simp) (by simp)).trans (l 0 n.succ_pos)
    refine (Rk.triangle ..).trans ((add_le_add (rk_iInf (U' := ⊥) (hit M a (a + h) <| x ·) fun i => (Rk.mono_left ?_).trans ih)
      (le_mul_of_one_le_of_le (one_le_pow₀ (a := (d + 2 : ENNReal)) (n := n) (le_add_left one_le_two)) first)).trans_eq (by push_cast; ring))
    rw [Submodule.map_le_iff_le_comap, socle, succ_nsmul', ← add_assoc]
    exact fun v k => (Submodule.mem_iInf _).2 fun s => (sectionAction_sectionAction (Summit.Model.Over.mem_step (mem i) a) (Summit.Model.Over.mem_step s.2 _) v).trans
      ((Submodule.mem_iInf _).1 k ⟨_, Y.sec_le (add_comm ..).le (Y.all.mul s.2 (mem i))⟩)

end

variable {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {O : Order X H} {W V : Bool → GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {F : Finset (Deg H)}

set_option maxHeartbeats 800000 in
theorem LatticeWithQuotients.exists_near (S : LatticeWithQuotients O 𝕋 W C η θ) {M} (i : M ⟶ S.M) (p : ∀ j, M ⟶ V j) [∀ j, HasLengths (V j)] (Δ : Values.Bed H 𝕋) {ι} (of : Δ.R.IsRowMatrixModel M ι) (f : ∀ j, Shadow (W j) (V j) T)
    (val : ∀ j a v, ((f j).app a).hom (((S.g j).app a).hom ((i.app a).hom v)) = ((p j).app a).hom v) (onto : ∀ a ∈ T, Function.Surjective (i.app a).hom) (first : O.k ∈ T)
    (same : ∀ ⦃a R U⦄, a ∈ T → LiesOn R (Submodule.map (S.ι a) U) → LiesOn R ((U.comap (i.app a).hom).map (ι a))) (pos : 0 ≤ C ∧ 0 ≤ η ∧ 0 ≤ ε)
    (rows : ∀ j, ∀ a ∈ (O.on F).rows, a ∈ O.rows ∧ Finite' 𝕋.base.C ((W j).obj a) ∧ LiesOn (.range GaussianFoundations.TestsBoundedBy.odd) (((p j).app a).hom.ker.map (ι a)) ∧
      (∀ z ∈ O.𝒵, (V j).act a (a + z) (X.self.all.of z 1) = 0) ∧ ∀ l ≤ d + 1, ∃ m, letI e := ((f j).app ⟨a + l • O.k, m⟩).hom; Rk e.ker ⊥ ≤ .ofReal ε ∧ Rk ⊤ e.range = 0) :
    ∃ E : LatticeWithQuotients (O.on F) 𝕋 V C (2 ^ (d + 1) * ε + η) θ, E.Γ = Δ := by
  obtain ⟨C0, η0, ε0⟩ := pos
  choose mem fin odd kills near using rows
  replace mem := mem true
  have here j {a} (m : a ∈ (O.on F).rows) : ∃ m, letI e := ((f j).app ⟨a, m⟩).hom; Rk e.ker ⊥ ≤ .ofReal ε ∧ Rk ⊤ e.range = 0 := by
    have := near j a m 0 (Nat.zero_le _); rwa [zero_smul, add_zero] at this
  have inside {a} m := (here true (a := a) m).1
  have both : ε + η ≤ 2 ^ (d + 1) * ε + η := add_le_add (le_mul_of_one_le_left ε0 (one_le_pow₀ one_le_two)) le_rfl
  have less := (le_add_of_nonneg_left ε0).trans both; have up := ENNReal.ofReal_le_ofReal less
  have ker j {a} (m : a ∈ T) : ((S.g j).app a).hom.ker.comap (i.app a).hom ≤ ((p j).app a).hom.ker := fun v (z : _ = _) => (val j ⟨a, m⟩ v).symm.trans ((congrArg _ z).trans (map_zero _))
  have gen a : (Products.GradedSubmodules.gen (M := S.M) (a := O.k) ⊤).1 a ≤ ((Products.GradedSubmodules.gen (M := M) (a := O.k) ⊤).1 a).map (i.app a).hom := iSup₂_le fun x m => by
    rintro _ ⟨v, -, rfl⟩; obtain ⟨v, rfl⟩ := onto _ first v
    exact ⟨_, mem_gen m v, Products.Rough.hom_act i x v⟩
  have total j {a U A} (m : a ∈ T) (l : U ≤ Submodule.map (i.app a).hom A) : Rk ⊤ (A ⊔ ((p j).app a).hom.ker) ≤ Rk ⊤ (U ⊔ ((S.g j).app a).hom.ker) :=
    Link.gauge_le Rk (i.app a).hom fun v _ => ⟨trivial, fun k => by
      obtain ⟨_, x, y, k, e⟩ := Submodule.mem_sup.1 k; obtain ⟨w, o, rfl⟩ := l x
      exact Submodule.mem_sup.2 ⟨w, o, v - w, ker j m (by rwa [Submodule.mem_comap, map_sub, ← e, add_sub_cancel_left]), add_sub_cancel ..⟩⟩
  have size j {a} (m : a ∈ (O.on F).rows) : (∀ {U A}, U ≤ Submodule.comap ((f j).app ⟨a, inside m⟩).hom A → ex ⊤ A ≤ ex ⊤ U) ∧
      dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj a)) ≤ dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((V j).obj a)) + ε := by
    obtain ⟨⟨_, few, dense⟩, _⟩ := And.intro (here j m) (fin j a m)
    refine ⟨fun l => ENNReal.toReal_mono (Rk.ne_top _ _) ((Rk.triangle ..).trans (add_le_of_nonpos_of_le dense.le (by rw [← Submodule.map_top, Rk.map_left]; exact Rk.anti_right l))), ?_⟩
    exact (Products.Rough.ex_triangle _ ((f j).app ⟨a, inside m⟩).hom.ker _).trans (add_le_add (ENNReal.toReal_mono (Rk.ne_top _ _) (Rk.comap_le _ ⊤ ⊥)) (ENNReal.toReal_le_of_le_ofReal ε0 few))
  refine ⟨⟨Δ, M, ι, of, p, fun a => ⨆ _ : a ∈ T, (S.U a).comap (i.app a).hom, S.w, fun a => ?_, fun j a m => ?_, fun a m => ?_, kills, fun j y a m b l k => ?_, fun a m b l k => ?_,
    fun a m x z l δ k => ?_⟩, rfl⟩
  · by_cases m : a ∈ T; · rw [iSup_pos m]; exact same m (S.lies a)
    rw [iSup_neg m, Submodule.map_bot]
    exact ⟨0, fun _ _ => ⟨∅, empty_subset _, countable_empty, fun _ _ => smul_zero _⟩, le_antisymm (by rintro _ ⟨_, rfl⟩; simp) ((saturated_bot (by simp)).trans bot_le)⟩
  · obtain ⟨-, flaw, fills, light⟩ := S.sides j a (mem a m)
    refine ⟨odd j a m, (kos_shadow (f j) (Values.axesOf O.ample S.w).mem fun l k => (near j a m l k).imp fun _ k => add_le_of_le_of_nonpos k.1 k.2.le).trans ?_,
      ((size j m).1 ?_).trans (fills.trans less), (mul_le_mul_of_nonneg_left ((size j m).1 bot_le) C0).trans light⟩
    · rw [ENNReal.ofReal_add (by positivity) η0, ENNReal.ofReal_mul' ε0]; exact add_le_add (by norm_cast) flaw
    rintro _ ⟨_, k, rfl⟩; obtain ⟨v, o, rfl⟩ := gen a k; exact ⟨v, o, (val j ⟨a, _⟩ v).symm⟩
  · obtain ⟨ties, full⟩ := S.ties a (mem a m)
    rw [iSup_pos (inside m)]
    simp only [IsNearIsoToQuotients, Transport.Frame.gauge_eq, inf_top_eq] at ties ⊢
    refine ⟨fun j => ⟨(total j (inside m) (Submodule.map_comap_eq_of_surjective (onto a (inside m)) _).ge).trans ((ties j).1.trans up), fun l => ?_⟩,
      fun j => le_trans (total j (inside m) (by rintro _ ⟨k, l⟩; obtain ⟨v, o, rfl⟩ := gen a l; exact ⟨v, ⟨k, o⟩, rfl⟩)) ((full j).trans (add_le_add up up))⟩
    refine (Rk.triangle _ ((S.U a ⊓ ((S.g j).app a).hom.ker).comap (i.app a).hom) _).trans
      (le_trans (add_le_add (le_trans ?_ (here j m).2.1) (le_trans ((Rk.anti_right (ker l (inside m))).trans (Rk.comap_le ..)) ((ties j).2 l)))
        ((ENNReal.ofReal_add ε0 η0).ge.trans (ENNReal.ofReal_le_ofReal both)))
    apply Link.gauge_le Rk (((S.g j).app a).hom ∘ₗ (i.app a).hom)
    exact fun v k => ⟨(val j ⟨a, _⟩ v).trans k.2, And.intro k.1⟩
  · obtain ⟨fills, long⟩ := S.units j a (mem a m) b (mem b l) k
    refine ⟨((size j l).1 ?_).trans (fills.trans less), by linarith only [long, both, (size j l).2, show dm _ ≤ dm _ from (size j m).1 (A := ⊥) bot_le]⟩
    rintro _ ⟨v, rfl⟩; exact ⟨_, congr($((f j).comm ⟨a, inside m⟩ ⟨b, inside l⟩ (Tests.Filtration.of_mem ..)) v).symm⟩
  · rw [iSup_pos (inside m), iSup_pos (inside l)]; exact fun _ _ _ r => ((S.letters a (mem a m) b (mem b l) k).pull i r).trans up
  rw [iSup_pos (inside m), iSup_pos (inside l)]
  exact (S.base a (mem a m) x z (mem _ l) δ k).mono fun _ k => k.mono fun _ k p q => (k p q).pull i

variable (d) in
noncomputable irreducible_def finitenessThreshold [NeZero d] : ℕ := (Sums.exists_finite d).choose

structure IsClear [NeZero d] (O : Order X H) (W : Bool → GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) (F : Finset (Deg H)) (n : ℕ) (t : Deg H) (ε : ℝ) : Prop where
  finite (j : Bool) (a : Deg H) : Cvx a → Finite' 𝕋.base.C ((W j).obj a)
  first : Weak.ample H O.k ∧ Cvx (t - O.k)
  top : Transport.IsAmple (X.self.all.rich H) t ∧ finitenessThreshold d • t ∈ O.rows ∧ ∀ j, Clear (W j) t (finitenessThreshold d • t) ε
  rows : ∀ a ∈ (O.on F).rows, a + d • O.k ∈ O.rows ∧ Cvx (a - O.k)
  clear : ∀ a ∈ (· • O.k) '' Icc 1 n ∪ image2 (· + d • O.k + · • O.k) (O.on F).rows (Iic (d + 1)), (Weak.ample H a ∧ Cvx (t - a)) ∧ ∀ j, Clear (W j) a t ε

set_option maxHeartbeats 800000 in
theorem LatticeWithQuotients.exists_finite [NeZero d] (S : LatticeWithQuotients O 𝕋 W C η θ) {t} (k : IsClear O W F n t ε) (onto : ∀ j a, Function.Surjective ((S.g j).app a).hom) (pos : 0 ≤ C ∧ 0 ≤ η ∧ 0 ≤ ε) :
    ∃ (V : Bool → GrMod (X.self.all.deg H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ))
      (E : LatticeWithQuotients (O.on F) 𝕋 (fun j => ((rowModuleFunctor _ _).obj (V j)).twist (d • O.k)) C (2 ^ (d + 1) * ((d + 2) * ε) + η) θ),
      (∀ a, E.Γ.R.dim a ≤ S.Γ.R.dim (a + d • O.k) ∧ ∀ ⦃v ω⦄, Values.Hall S.Γ.R (a + d • O.k) v ω → Values.Hall E.Γ.R a v ω) ∧
      ∀ j, Summit.Generic.Casts (W j) ((rowModuleFunctor _ _).obj (V j)) (Prime.Rays.bare X.self H) O.k n ((d + 2) * ε) ∧
        ∀ i ∈ Icc 1 n, RamanujanBound.len ((V j).obj (i • O.k)) ≤ dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj (i • O.k))) := by
  obtain ⟨⟨fin, -, ⟨am, top, last⟩, rows, clear⟩, one, main⟩ := And.intro k (finitenessThreshold_def d ▸ (Sums.exists_finite d).choose_spec)
  have ε0 : 0 ≤ (d + 2) * ε := mul_nonneg (by positivity) pos.2.2
  let T := {a | Weak.ample H a ∧ Cvx (t - a)}
  have high : Weak.ample H (finitenessThreshold d • t) := (Nat.cast_smul_eq_nsmul ℝ _ t) ▸ am.smul (Nat.cast_pos.2 one)
  obtain ⟨M, i, Δ, ι, of, less, fills, same, small⟩ := Sums.exists_cover S.Γ S.of (S := T) (fun _ m => S.Γ.good m.1) t (finitenessThreshold d • t) S.g fun j N g =>
    main g (fun a c => (Prime.Rays.elength_eq_rank_top_bot _).trans_ne (fin j a c).1) ⟨am, Cvx.zero.congr⟩ am fun _ => And.right
  choose V p dense le null dead using fun j => Sums.exists_finite_span₂ _ (small j) (Sums.eventualKernel_comp i (S.g j))
  clear main small
  have ker j a : ((i ≫ S.g j).app a).hom.ker ≤ ((p j).app a).hom.ker := (Submodule.comap_mono (Sums.ker_le_eventualKernel (S.g j))).trans (le j a)
  choose f val using fun j => exists_shade (T := T) (i ≫ S.g j) (p j) (fun a m => (onto j a).comp (fills a m)) (ker j)
  have near j {a} m : letI e := ((f j).app ⟨a, (clear a m).1⟩).hom; Rk e.ker ⊥ ≤ .ofReal ((d + 2) * ε) ∧ Rk ⊤ e.range = 0 := by
    refine ⟨?_, le_zero_iff.1 ((Rk.anti_right (by rintro _ ⟨v, rfl⟩; exact ⟨_, val j ⟨a, _⟩ v⟩)).trans (dense j a).le)⟩
    refine (Rk.mono_left fun w z => ?_ : _ ≤ Rk (((p j).app a).hom.ker.map ((i ≫ S.g j).app a).hom) ⊥).trans ((Rk.map_left ..).trans_le ((Rk.triangle ..).trans
      (add_le_of_nonpos_of_le (null j a).le ((Rk.comap_le (i.app a).hom ..).trans ((Sums.eventualKernel_le _ ((clear a m).2 j) (last j)).trans_eq ?_)))))
    · obtain ⟨v, rfl⟩ := (onto j a).comp (fills a (clear a m).1) w; exact ⟨v, (val j ⟨a, _⟩ v).symm.trans z, rfl⟩
    rw [ENNReal.ofReal_mul' pos.2.2, ← add_one_mul]; norm_cast
  have long (j : Bool) : HasLengths ((rowModuleFunctor _ _).obj (V j)) := fun a => ⟨(Prime.Rays.elength_eq_rank_top_bot _).symm.trans_ne (Summit.Generic.hasRows_rowModule (V j) a)⟩
  have shift {b} : b ∈ (O.on (F.image (· + d • O.k))).rows ↔ ∃ a ∈ (O.on F).rows, a + d • O.k = b := by
    simp only [Order.rows, Finset.coe_image, image2_image_left, add_right_comm _ (d • O.k), ← image_image2 (· + · • O.Z) (· + d • O.k)]; rfl
  have first : O.k ∈ T := k.first
  obtain ⟨E, rfl⟩ := S.exists_near (F := F.image (· + d • O.k)) i p Δ of f val fills first same ⟨pos.1, pos.2.1, ε0⟩ fun j b m => by
    obtain ⟨a, l, rfl⟩ := shift.1 m
    have mem : a + d • O.k ∈ T := by simpa only [zero_smul, add_zero] using! (clear _ (.inr ⟨a, l, 0, Nat.zero_le _, rfl⟩)).1
    refine ⟨(rows a l).1, fin j _ (Weak.isConvex_of_ample mem.1), ?_, fun z k => dead j _ _ _ fun v => Sums.ker_le_eventualKernel (S.g j) (show _ ∈ ((i ≫ S.g j).app _).hom.ker from ?_), fun r k => ⟨_, near j (.inr ⟨a, l, r, k, rfl⟩)⟩⟩
    · refine (same mem (Sums.liesOn_eventualKernel (t := t) S.Γ S.of _ (S.Γ.good mem.1) (S.Γ.good high) (S.sides j _ top).1)).imp fun _ => .imp_right (Eq.trans · ?_)
      exact (Rk.closure_mono (Submodule.map_mono (le j _))).antisymm (Rk.le_closure_iff.2 ((Rk.closure_left ..).trans (le_zero_iff.1 ((Rk.map_le ..).trans (null j _).le))))
    rw [LinearMap.mem_ker, Products.Rough.hom_act, S.kills j _ (rows a l).1 z k]; rfl
  obtain ⟨G, later⟩ := E.exists_twist_dim_eq_hall₂ (F := F) (e := d • O.k) (Nat.cast_smul_eq_nsmul ℝ d O.k ▸ O.ample.smul (Nat.cast_pos.2 (NeZero.pos d)))
    fun a m => ⟨shift.2 ⟨a, m, rfl⟩, (rows a m).2⟩
  refine ⟨V, G, fun a => ⟨(later a).1.trans_le (less _).1, fun _ _ k => (later a).2 ((less _).2 _ _ k)⟩, fun j => ?_⟩
  have sub : Summit.Generic.window (Prime.Rays.bare X.self H) O.k n ⊆ T := by rintro _ ⟨r, m, rfl | ⟨_, ⟨⟩, -⟩⟩; exact (clear _ (.inl ⟨r, Finset.mem_Icc.1 m, rfl⟩)).1
  have few {a} (m : a ∈ T) := (Prime.Rays.elength_eq_rank_top_bot _).trans_ne (fin j a (Weak.isConvex_of_ample m.1)).1
  refine ⟨⟨(few <| sub ·), (f j).mono sub, fun r m => ?_⟩, fun r m => ?_⟩
  · have := near j (.inl ⟨r, Finset.mem_Icc.1 m, rfl⟩); exact Prime.Rays.error_of_off (few (sub ⟨r, m, .inl rfl⟩)) ε0 (add_le_of_le_of_nonpos this.1 this.2.le)
  rw [← ENNReal.toReal_ofReal (RamanujanBound.len_nonneg _), ← Transport.Frame.length_gradedPoints_obj, Prime.Rays.elength_eq_rank_top_bot]
  exact ENNReal.toReal_mono (fin j _ (Products.Rough.convex_nsmul O.ample.nef r)).1
    ((Rk.triangle ..).trans (add_le_of_nonpos_of_le (near j (.inl ⟨r, m, rfl⟩)).2.le (le_self_add.trans (Rk.range_add_ker _).le)))

end FormsAsCovers.Summit.Robustness.Compare
