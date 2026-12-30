import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Modules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.OddSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Quotient

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Generic
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset GenericFibreTheory.Rational Robustness.Ranks
open FormsAsCovers.Rate.Fast (HasRows len_toSpaces)
open Transport.Frame (rowModuleFunctor liftToModuleHom)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {R : Type} [Ring R] [BigLength R]
  {V M : GrMod 𝒜 (ModuleCat.{0} R)} {W : Set G}

variable (M) in
def Part.vanishingSubmodule (t : G) : Part M := ⟨fun a => ⨅ s : 𝒜 (t - a), (M.act a t s).hom.ker, fun _ _ _ m v l => (Submodule.mem_iInf _).2 fun s =>
  (congr($(act_comp M m t s) v)).symm.trans ((Submodule.mem_iInf _).1 l ⟨_, mul_mem_sub m s.2⟩)⟩

variable (V W) in
abbrev Part.spanned : Part V := (Shadow.of (W := W) (𝟙 V)).gen ⊤

theorem Shadow.exists_hom (f : Shadow V M W) (t : W) : ∃ g : (Part.spanned V W).sub ⟶ (Part.vanishingSubmodule M t).quot, ∀ (a : W) v, (g.app a).hom v = Submodule.Quotient.mk ((f.app a).hom v.1) := by
  let rel a v w := ∀ s : 𝒜 (t - a), (M.act a t s).hom w = (f.app t).hom ((V.act a t s).hom v)
  have step {a b s v w} (m : s ∈ 𝒜 (b - a)) (k : rel a v w) : rel b ((V.act a b s).hom v) ((M.act a b s).hom w) := fun x => by
    simpa only [act_comp _ m] using! k ⟨_, mul_mem_sub m x.2⟩
  have start (a : W) v : rel a v ((f.app a).hom v) := fun s => congr($((f.comm a t s.2).symm) v)
  have same {a v w w'} (k : rel a v w) (l : rel a v w') : ((Part.vanishingSubmodule M t).row a).mkQ w = Submodule.mkQ _ w' :=
    (Submodule.Quotient.eq _).2 ((Submodule.mem_iInf _).2 fun s => LinearMap.sub_mem_ker_iff.2 ((k s).trans (l s).symm))
  have each a (v : (Part.spanned V W).row a) : ∃ w, rel a v w := (iSup₂_le fun b s => by rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩; exact ⟨_, step s.2 (start b v)⟩ : (Part.spanned V W).row a ≤
    { carrier := {v | ∃ w, rel a v w}, zero_mem' := ⟨0, by simp [rel]⟩, add_mem' := fun ⟨x, k⟩ ⟨y, l⟩ => ⟨x + y, fun s => by simp [k s, l s]⟩,
      smul_mem' := fun c _ ⟨x, k⟩ => ⟨c • x, fun s => by simp [k s]⟩ }) v.2
  choose w k using each
  exact ⟨GrMod.homMk (fun a => ModuleCat.ofHom ⟨⟨(Submodule.mkQ _ <| w a ·), fun x y => same (w' := w a x + w a y) (k a _) fun s => by simp [k a _ s]⟩,
    fun c x => same (w' := c • w a x) (k a _) fun s => by simp [k a _ s]⟩) fun a b s m => by
      rw [GrMod.mk'_act m, GrMod.mk'_act m]; exact ModuleCat.hom_ext (LinearMap.ext fun v => same (k b _) (step m (k a v))), fun a v => same (k a v) (start a v.1)⟩

local notation "𝔤" => Grand.ParametrisedFamilies.gauge R

set_option maxHeartbeats 1200000 in
theorem Shadow.exists_truncated [Algebra ℚ R] {r K : ℕ} {𝔸 : Axes 𝒜 r} {M : GrMod 𝒜 (Spaces R)} {η} (f : Shadow V ((rowModuleFunctor _ _).obj M) ((· • 𝔸.h) '' Set.Icc 1 K)) (one : 1 ≤ K)
    (reg : ∀ n ∈ Set.Icc 1 K, koszulHomologyLength₃ 𝔸 M (n • 𝔸.h) ≤ η) (onto : ∀ a, 𝔤 ⊤ (f.app a).hom.range ≤ .ofReal η) :
    ∃ (T N : _) (u : M ⟶ T) (v : N ⟶ T) (p : (Part.spanned V ((· • 𝔸.h) '' Set.Icc 1 K)).sub ⟶ (rowModuleFunctor _ _).obj N), (∀ a, elen (Limits.cokernel (p.app a)) = 0) ∧
      (∀ a b, ∀ s ∈ 𝒜 (b - a), V.act a b s = 0 → N.act a b s = 0) ∧ ∀ n ∈ Set.Icc 1 K, isoError (u.app (n • 𝔸.h)) ≤ (r + 2) ^ K * η ∧ isoError (v.app (n • 𝔸.h)) ≤ η := by
  obtain ⟨g, eq⟩ := f.exists_hom ⟨_, K, ⟨one, le_rfl⟩, rfl⟩
  have z := koszulHomologyLength_nonneg₂.trans (reg 1 ⟨le_rfl, one⟩); have rows := hasRows_rowModule M
  let T := Part.vanishingSubmodule ((rowModuleFunctor _ _).obj M) (K • 𝔸.h); let J := (⊤ : Part _).map g
  have size a : elen (T.quot.obj a) = 𝔤 ⊤ (T.row a) := by rw [elen_eq_top_bot, ← Submodule.range_mkQ (T.row a), ← Submodule.map_top, QuaternionForms.Gauge.map_bot, Submodule.ker_mkQ]
  have fin : HasRows T.quot := fun a => (size a).trans_ne (Part.finite rows _ _)
  let p : (Part.spanned V _).sub ⟶ J.sub := GrMod.homMk (fun a => ModuleCat.ofHom ((g.app a).hom.codRestrict _ fun v => ⟨v, trivial, rfl⟩)) fun a b s m => by
    rw [J.act_sub m]; exact ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext congr($(g.comm a b s) v))
  have epi a : Epi (p.app a) := (ModuleCat.epi_iff_surjective _).2 fun ⟨_, v, _, e⟩ => ⟨v, Subtype.ext e⟩
  refine ⟨_, spaces (J.finite_sub fin), (pointRowsModuleIso M).hom ≫ spacesMap rows fin T.proj, spacesMap _ _ J.ι, liftToModuleHom ((GrMod.mapCoefficientsFunctor 𝒜 (toQuot R)).map p),
    fun a => have : Epi (((GrMod.mapCoefficientsFunctor 𝒜 (toQuot R)).map p).app a) := (toQuot R).map_epi (p.app a); Frame.null_liftToModuleHom _ a, fun a b s m k => ?_, fun n i => ⟨?_, ?_⟩⟩
  · have : J.sub.act a b s = 0 := Limits.zero_of_epi_comp (p.app a) (by rw [← p.comm, show (Part.spanned V _).sub.act a b s = 0 by rw [Part.act_sub _ m]; ext; simp [k], Limits.zero_comp])
    exact ObjectProperty.hom_ext _ ((congrArg (toQuot R).map this).trans ((toQuot R).map_zero ..))
  · obtain ⟨φ, _⟩ := T.exists_mono rows (pointRowsModuleIso M)
    have small := rank_down (𝔸 := 𝔸) (q := K - n) (n := K - n) (a := n • 𝔸.h) (η := η) φ (fun k l => by rw [← add_smul]; exact reg _ ⟨i.1.trans le_self_add, by omega⟩) (by
      rw [← add_smul, Nat.add_sub_cancel' i.2, rank_of_mono, Part.len_subquotient_eq, QuaternionForms.Gauge.eq_zero]; exacts [z, fun v l => by
        exact (congr($(((rowModuleFunctor R 𝒜).obj M).act_one (K • 𝔸.h)) v)).symm.trans ((Submodule.mem_iInf _).1 l ⟨1, (sub_self (K • 𝔸.h)).symm ▸ SetLike.GradedOne.one_mem⟩)]) le_rfl
    have sum := congrArg ENNReal.toReal ((𝔤).add_of_le (le_top (a := T.row (n • 𝔸.h))) bot_le)
    rw [ENNReal.toReal_add (Part.finite rows _ _) (Part.finite rows _ _), ← elen_eq_top_bot, Frame.length_gradedPoints_obj, ENNReal.toReal_ofReal (len_nonneg _), ← size] at sum
    rw [rank_of_mono, Part.len_subquotient_eq] at small
    have : RamanujanBound.rank (((pointRowsModuleIso M).hom ≫ spacesMap rows fin T.proj).app (n • 𝔸.h)) = (elen (T.quot.obj (n • 𝔸.h))).toReal :=
      (rank_epi_comp ((pointRowsModuleIso M).hom.app _) _).trans ((rank_spacesMap ..).trans (by rw [erank_gauge, elen_eq_top_bot]; exact congrArg (fun U => (𝔤 U ⊥).toReal) (Submodule.range_mkQ _)))
    rw [isoError_eq, this, show len ((spaces fin).obj (n • 𝔸.h)) = _ from len_toSpaces ..]
    linarith [show (𝔤 (T.row (n • 𝔸.h)) ⊥).toReal ≤ (r + 2) ^ K * η from small.trans (by gcongr; exacts [by linarith [r.cast_nonneg (α := ℝ)], K.sub_le n])]
  have sum := congrArg ENNReal.toReal ((𝔤).add_of_le (le_top (a := J.row (n • 𝔸.h))) bot_le)
  rw [ENNReal.toReal_add (Part.finite fin _ _) (Part.finite fin _ _), ← elen_eq_top_bot] at sum
  have : (𝔤 ⊤ (J.row (n • 𝔸.h))).toReal ≤ η := ENNReal.toReal_le_of_le_ofReal z <| le_trans (((𝔤).mono (by simp) (by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨⟨v, (Shadow.of (W := (· • 𝔸.h) '' Set.Icc 1 K) (𝟙 V)).le_gen ⊤ ⟨n • 𝔸.h, n, i, rfl⟩ (x := v) trivial⟩, trivial, eq ⟨_, n, i, rfl⟩ _⟩)).trans ((𝔤).map_le (T.row _).mkQ ..)) (onto ⟨_, n, i, rfl⟩)
  rw [isoError_eq, rank_spacesMap, len_toSpaces, len_toSpaces, erank_gauge, show (J.ι.app (n • 𝔸.h)).hom.range = J.row _ from Submodule.range_subtype _,
    show elen (J.sub.obj (n • 𝔸.h)) = 𝔤 (J.row (n • 𝔸.h)) ⊥ from (elen_eq_top_bot _).trans ((𝔤).top_bot_subtype _)]
  linarith

end

open GaussianFoundations.Laurent QuaternionForms Grand.Variety Robustness.Values Matrix
open GaussianFoundations.TestsBoundedBy (spare)

variable {P : Type} [Grand.Limit.Divisors P] {d K N : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {η : ℝ} {D : Set (P → ℝ)}
  {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {𝔸 : Axes (𝕐.all.deg H) d}

set_option maxHeartbeats 1200000 in
theorem Casts.exists_covers (Γ : Bed H 𝕋) {ι} (of : Γ.R.IsRowMatrixModel V ι) {X Y : Part V} {M κ} (k : Casts (Y.mod X) ((rowModuleFunctor _ _).obj M) κ 𝔸.h K η) (le : N + d + 1 ≤ K)
    (odd : ∀ n ∈ Set.Icc 1 K, Γ.G (n • 𝔸.h) ∧ Weak.Invariant ((Y.row _).map (ι (n • 𝔸.h)))) (reg : ∀ n ∈ Set.Icc 1 K, Robustness.Ranks.koszulHomologyLength₃ 𝔸 M (n • 𝔸.h) ≤ η)
    (small : AreSmall 𝕐 D ((N : ℝ)⁻¹ • 𝔸.h)) (kill : ∀ g : Deg H, g.1 ∈ D → ∀ n ∈ Set.Icc 1 N, V.act (n • 𝔸.h) (n • 𝔸.h + g) (𝕐.all.of g 1) = 0) :
    ∃ (Δ : Bed H 𝕋) (T M' : _) (u : M ⟶ T) (v : M' ⟶ T), (∀ a, Δ.R.dim a ≤ Γ.R.dim a ∧ ∀ v ω, Hall Γ.R a v ω → Hall Δ.R a v ω) ∧
      Robustness.Values.Covers Δ D 𝔸.h N ((1 + weight d * ((d + 2) ^ K + 1)) * η) M' ∧ ∀ n ∈ Set.Icc 1 K, isoError (u.app (n • 𝔸.h)) ≤ (d + 2) ^ K * η ∧ isoError (v.app (n • 𝔸.h)) ≤ η := by
  obtain ⟨f, err⟩ := k.near
  have z := koszulHomologyLength_nonneg₂.trans (reg 1 ⟨le_rfl, by omega⟩)
  let q : Y.sub ⟶ Y.mod X := GrMod.homMk (fun a => ModuleCat.ofHom ((X.row a).mkQ.submoduleMap _)) fun _ _ _ m => by rw [Part.act_mod m, Y.act_sub m]; rfl
  obtain ⟨T, M', u, v, p, null, zero, near⟩ := ((Shadow.of q).comp (f.mono (W' := (· • 𝔸.h) '' Set.Icc 1 K) fun _ ⟨n, i, e⟩ => ⟨n, mem_Icc.2 i, .inl e.symm⟩)).exists_truncated (by omega) reg <| by
    rintro ⟨_, n, i, rfl⟩
    exact le_trans (Gauge.anti_right _ (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (LinearMap.submoduleMap_surjective (X.row _).mkQ (Y.row _)))).ge)
      ((le_error (f.app (rung (mem_Icc.2 i))) (k.finite (rung (mem_Icc.2 i)).2) (hasRows_rowModule _ _)).2.trans (ENNReal.ofReal_le_ofReal (err n _)))
  obtain ⟨Δ, ι', -, shown, less⟩ := Γ.exists_shown of ((Part.spanned Y.sub ((· • 𝔸.h) '' Set.Icc 1 K)).ι ≫ Y.ι) fun b => by
    by_cases g : Γ.G b; swap; exact ⟨0, (absurd · g)⟩
    have inv : Weak.Invariant (((Part.spanned Y.sub ((· • 𝔸.h) '' Set.Icc 1 K)).row b).map (ι b ∘ₗ (Y.row b).subtype)) := fun t w m => by
      let U := ((Part.spanned Y.sub ((· • 𝔸.h) '' Set.Icc 1 K)).row b).map (ι b ∘ₗ (Y.row b).subtype)
      let Z : Submodule 𝕋.base.Cᵐᵒᵖ (Fin (Γ.n b) → 𝕋.base.C) := ⟨U.toAddSubmonoid.comap (DistribSMul.toAddMonoidHom _ (spare t)),
        fun c v k => show spare t • (c • v) ∈ U by
          rw [show spare t • (c • v) = MulOpposite.op (spare t • c.unop) • (spare t • v) from funext fun i => smul_mul' (spare t) (v i) c.unop]; exact U.smul_mem _ k⟩
      refine (Submodule.map_le_iff_le_comap.2 (iSup₂_le ?_) : U ≤ Z) m
      rintro ⟨_, n, i, rfl⟩ ⟨_, mem⟩ _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
      obtain ⟨s, m, rfl⟩ := Tests.Filtration.exists_of mem
      obtain ⟨w', o, e⟩ := (odd n i).2 t _ ⟨_, w.2, rfl⟩
      have val {s} (m : s ∈ 𝕐.all.sec ↑(b - n • 𝔸.h)) (w : Y.row (n • 𝔸.h)) : ι b ((Y.sub.act (n • 𝔸.h) b (𝕐.all.of (b - n • 𝔸.h) s)).hom w).1 = Γ.R.act _ b s *ᵥ ι _ w.1 := by
        rw [Y.act_sub (Tests.Filtration.of_mem ..)]; exact (of.comm (odd n i).1 g m _).symm
      refine ⟨_, (Part.spanned Y.sub _).keeps (Tests.Filtration.of_mem (F := 𝕐.all) (b - n • 𝔸.h) (t • s))
        ((Shadow.of (W := (· • 𝔸.h) '' Set.Icc 1 K) (𝟙 Y.sub)).le_gen ⊤ ⟨n • 𝔸.h, n, i, rfl⟩ (x := ⟨w', o⟩) trivial),
        (val (𝕐.hasSwaps.copy t m) _).trans (.trans ?_ (congrArg (spare t • ·) (val m w).symm))⟩
      rw [Γ.smul t m]; exact (congrArg _ e).trans (funext fun _ => by simp [mulVec, dotProduct, smul_sum])
    obtain ⟨Q, e⟩ := Weak.exists_odd_img (Rk.closed_closure _) inv.closure
    obtain ⟨B, reg, -⟩ := Mx.regular Q
    refine ⟨Q * B, fun _ => ?_⟩
    refine { ker := le_zero_iff.1 (le_trans ?_ (of.shows g).ker.le), fix := fun w => ?_, dense := le_zero_iff.1 ((Rk.mono_left (le_trans (by rw [Matrix.map_mul]; exact Mx.img_mul_le ..) e.le)).trans ?_) }
    · exact (Rk.anti_right (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)).le).trans (Rk.comap_le (((Part.spanned Y.sub _).ι ≫ Y.ι).app b).hom (ι b).ker ⊥)
    · obtain ⟨x, l⟩ := e.ge (Rk.le_closure _ ⟨_, w.2, rfl⟩)
      exact (congrArg _ l.symm).trans (.trans (by rw [Mx.lin_apply, mulVec_mulVec, ← Matrix.map_mul, reg]) l)
    · rw [Rk.closure_left]; refine le_of_eq (Rk.eq_zero ?_); rintro _ ⟨w, m, e⟩; exact ⟨⟨w, m⟩, e⟩
  refine ⟨Δ, T, M', u, v, less, ⟨⟨_, ι', p, shown, fun n _ => le_trans (le_of_eq ?_) ((null (n • 𝔸.h)).trans_le bot_le)⟩, ⟨𝔸, rfl, fun n i => ?_⟩, small, fun g m n i => ?_⟩, near⟩
  · refine .trans ?_ (objectLength_congr (ModuleCat.cokernelIsoRangeQuotient (p.app (n • 𝔸.h)))).symm
    exact ((congrArg (Rk · ⊥) ((Submodule.map_top _).trans (Submodule.range_mkQ _)).symm).trans ((Rk.map_bot ..).trans (congrArg _ (Submodule.ker_mkQ _)))).symm
  · have l k (o : k < d + 2) := add_smul n k 𝔸.h ▸ near (n + k) ⟨by have := i.1; omega, by have := i.2; omega⟩
    linarith [(defect_le_add_of_isoError_le u (l · · |>.1)).2, (defect_le_add_of_isoError_le v (l · · |>.2)).1, reg n ⟨i.1, by have := i.2; omega⟩]
  have o : 𝕐.all.of g 1 ∈ 𝕐.all.deg H (n • 𝔸.h + g - n • 𝔸.h) := by rw [add_sub_cancel_left]; exact Tests.Filtration.of_mem ..
  exact zero _ _ _ o (by rw [Y.act_sub o]; ext; simp [kill g m n i])

end FormsAsCovers.Summit.Generic
