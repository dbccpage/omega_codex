import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.CellProducts.CoveredModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.WeakModuleSubquotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.LimitComplex

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport GenericFibreTheory.Rational Generic QuaternionForms Filter
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Rate.Fast (HasRows len_toSpaces)
open Transport.Frame (rowModuleFunctor gauge_eq)
open Robustness.Values (Bed Hall)

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

section
open Robustness.Hodge
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [BigLength R] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {V M : GrMod 𝒜 (ModuleCat.{0} R)} {W : Set G} {a b : G} [Module ℝ G]

theorem homol_shadow (f : Shadow V M W) (p) (x : IsEmpty (Idx r (p - 1)) ∨ b - 𝔸.h ∈ W) (y : b ∈ W) (z : b + 𝔸.h ∈ W) {δ} (ker : 𝔤 (f.app ⟨_, z⟩).hom.ker ⊥ ≤ δ)
    (onto : 𝔤 ⊤ (f.app ⟨b, y⟩).hom.range ≤ δ) : homol 𝔸 M p b ≤ 2 ^ (r + 1) * δ + (2 ^ (r + 1) * δ + homol 𝔸 V p b) := by
  have comm (a b : W) (e : b.1 - a = 𝔸.h) (p q v) : (f.app b).hom.compLeft _ (delta 𝔸 V p q a b v) = delta 𝔸 M p q a b ((f.app a).hom.compLeft _ v) := by
    have k (S T) (v) : (f.app b).hom (V.act a b (Koszul.coef 𝔸.cen S T).1 v) = M.act a b (Koszul.coef 𝔸.cen S T).1 ((f.app a).hom v) := congr($(f.comm' a b _) v)
    ext; simp [delta, k]
  have pi {U : Type} [AddCommGroup U] [Module R U] {C D : Submodule R U} (l : 𝔤 C D ≤ δ) (p) : 𝔤 (.pi .univ fun _ : Idx r p => C) (.pi .univ fun _ => D) ≤ 2 ^ (r + 1) * δ :=
    gauge_le_idx 𝔤 (r := r) (p := p) (X' := C) (Y' := D) .proj (fun T _ m => m T trivial) (fun _ m T _ => m T) fun _ => l
  let F := (f.app ⟨b, y⟩).hom.compLeft (Idx r p)
  refine ((Grand.ParametrisedFamilies.gauge R).triangle _ (F.range ⊓ cycles 𝔸 M p b) _).trans (add_le_add ?_ ?_)
  · exact ((Grand.ParametrisedFamilies.gauge R).inf_self ..).trans_le (((Grand.ParametrisedFamilies.gauge R).mono (by simp) (LinearMap.range_compLeft ..).ge).trans (pi onto p))
  refine ((Grand.ParametrisedFamilies.gauge R).comap_comap F ..).ge.trans (((Grand.ParametrisedFamilies.gauge R).triangle _ (cycles 𝔸 V p b) _).trans (add_le_add ?_ ((Grand.ParametrisedFamilies.gauge R).anti_right ?_)))
  · refine le_trans ?_ (((Grand.ParametrisedFamilies.gauge R).comap_le (delta 𝔸 V p (p + 1) b (b + 𝔸.h)) ..).trans (pi ker (p + 1)))
    exact (Grand.ParametrisedFamilies.gauge R).mono (fun v k T _ => congrFun ((comm ⟨b, y⟩ ⟨_, z⟩ (add_sub_cancel_left ..) p (p + 1) v).trans k) T) fun v k => funext (k · trivial)
  · rintro _ ⟨v, rfl⟩
    obtain _ | x := x; rw [Subsingleton.elim v 0, map_zero]; exact zero_mem _
    exact ⟨_, (comm ⟨_, x⟩ ⟨b, y⟩ (sub_sub_cancel ..) _ _ v).symm⟩

theorem koszul_shadow (f : Shadow V M W) {δ} (l : ∀ a, Function.Surjective (f.app a) ∧ 𝔤 (f.app a).hom.ker ⊥ ≤ δ) (m : ∀ n ≤ r + 2, a + n • 𝔸.h ∈ W) :
    koszul 𝔸 M a ≤ (r + 2) * (2 ^ (r + 1) * δ) + ((r + 2) * (2 ^ (r + 1) * δ) + koszul 𝔸 V a) := by
  refine (Finset.sum_le_sum fun (p : ℕ) i => have i := Finset.mem_range.1 i; homol_shadow f p ?_ (m p i.le) (by rw [add_assoc, ← succ_nsmul]; exact m _ i) (l _).2
    ((Gauge.eq_zero _ (LinearMap.range_eq_top.2 (l _).1).ge).trans_le zero_le)).trans_eq (by simp [Finset.sum_add_distrib, koszul])
  obtain _ | p := p
  exacts [.inl ⟨fun U => by have := U.2; omega⟩, .inr (by rw [succ_nsmul, ← add_assoc, add_sub_cancel_right]; exact m p (by omega))]

set_option maxHeartbeats 800000 in
theorem exists_image {X Y : Generic.Part V} {t} (e : Shadow (Y.mod X) M W) (top : t ∈ W) : ∃ J : Generic.Part (Generic.Part.vanishingSubmodule M t).quot,
    (∃ p : (Generic.Part.spanned Y.sub W).sub ⟶ J.sub, ∀ a, Function.Surjective (p.app a)) ∧ ∃ g : Shadow (Y.mod X) J.sub W, ∀ a, Function.Surjective (g.app a) ∧
      ∀ v, (g.app a).hom v = 0 → ∀ s ∈ 𝒜 (t - a), (e.app ⟨t, top⟩).hom (((Y.mod X).act a t s).hom v) = 0 := by
  obtain ⟨π, onto⟩ : ∃ π : Y.sub ⟶ Y.mod X, ∀ a, Function.Surjective (π.app a) := ⟨GrMod.homMk (fun a => ModuleCat.ofHom ((X.row a).mkQ.submoduleMap _))
    fun _ _ _ m => by rw [Generic.Part.act_mod m, Y.act_sub m]; rfl, fun _ => LinearMap.submoduleMap_surjective _ _⟩
  generalize Y.mod X = Q at e π onto ⊢; generalize Y.sub = U at π onto ⊢
  obtain ⟨g, eq⟩ := ((Shadow.of π).comp e).exists_hom ⟨t, top⟩
  let T := Generic.Part.vanishingSubmodule M t; let J := (⊤ : Generic.Part _).map g; let k := e.comp (.of T.proj)
  refine ⟨J, ⟨GrMod.homMk (fun a => ModuleCat.ofHom ((g.app a).hom.codRestrict _ fun v => ⟨v, trivial, rfl⟩)) fun a b s m => by
    rw [J.act_sub m]; exact ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext congr($(g.comm a b s) v)), fun _ ⟨_, v, _, e⟩ => ⟨v, Subtype.ext e⟩⟩,
    ⟨fun a => ModuleCat.ofHom ((k.app a).hom.codRestrict _ ?_), fun a b s m => ?_⟩, fun a => ⟨fun ⟨_, v, _, z⟩ => ⟨π.app a v.1, Subtype.ext ((eq a v).symm.trans z)⟩, ?_⟩⟩
  · exact (onto a).forall.2 fun v => ⟨⟨v, (Shadow.of (W := W) (𝟙 U)).le_gen ⊤ a (x := v) trivial⟩, trivial, eq a _⟩
  · rw [J.act_sub m]; exact ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext congr($(k.comm a b m) v))
  intro v z s m
  exact congr($(e.comm a ⟨t, top⟩ m) v).trans ((Submodule.mem_iInf _).1 ((Submodule.Quotient.mk_eq_zero (T.row a)).1 (congrArg Subtype.val z)) ⟨s, m⟩)

theorem act_central {g s} (x : Subring.center B) (m : x.1 ∈ 𝒜 g) (k : s ∈ 𝒜 (b - a)) {a' b'} (p : a + g = a') (v) :
    (V.act b b' x).hom ((V.act a b s).hom v) = (V.act a' b' s).hom ((V.act a a' x).hom v) :=
  congr($((act_comp V k b' x.1).symm.trans ((congrArg _ (Subring.mem_center_iff.1 x.2 s).symm).trans (act_comp V (b := a') (by rwa [← p, add_sub_cancel_left]) b' s))) v)

theorem kills_spanned {g} (x : Subring.center B) (m : x.1 ∈ 𝒜 g) (z : ∀ a ∈ W, V.act a (a + g) x = 0) (p : (Generic.Part.spanned V W).sub ⟶ M) (onto : Function.Surjective (p.app a)) :
    M.act a b x = 0 := by
  by_cases e : a + g = b; swap; exact GrMod.act_of_ne _ m (by rwa [add_comm])
  have := (ModuleCat.epi_iff_surjective _).2 onto
  suffices (Generic.Part.spanned V W).sub.act a b x = 0 from Limits.zero_of_epi_comp (p.app a) (by rw [← p.comm, this, Limits.zero_comp])
  rw [Generic.Part.act_sub _ (by rwa [← e, add_sub_cancel_left])]
  refine ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ((iSup₂_le ?_ : (Generic.Part.spanned V W).row a ≤ (V.act a b x).hom.ker) v.2))
  rintro c s _ ⟨w, -, rfl⟩
  exact (act_central x m s.2 rfl w).trans (by rw [z c c.2]; exact map_zero _)

def image (V : GrMod 𝒜 (ModuleCat.{0} R)) {g} (x : Subring.center B) (m : x.1 ∈ 𝒜 g) : Generic.Part V := ⟨fun a => (V.act (a - g) a x).hom.range, by
  rintro a b s k _ ⟨v, rfl⟩
  exact ⟨V.act (a - g) (b - g) s v, congr($((act_comp V (by rwa [sub_sub_sub_cancel_right]) b x.1).symm.trans
    ((congrArg _ (Subring.mem_center_iff.1 x.2 s).symm).trans (act_comp V (a := a - g) (b := a) (by rwa [sub_sub_cancel]) b s))) v)⟩⟩
end

theorem exists_faithful (r : ℕ) [NeZero r] : ∃ q ≥ (1 : ℕ), ∀ (i : Frame.Case r) {t}, IsAmple i.A t → ∀ V : GrMod i.𝒜 (ModuleCat.{0} i.c.R), (∀ c ∈ i.A.nef, elen (V.obj c) ≠ ⊤) →
    ∀ {S : Set i.G} (top : t ∈ S), (∀ a ∈ S, t - a ∈ i.A.nef) → ∃ M, HasRows M ∧ ∃ e : Shadow V M S, ∀ s, 𝔤 ((e.app ⟨t, top⟩).hom.ker.map (V.act t (q • t) s).hom) ⊥ = 0 := by
  refine (exists_shadow r 1).imp fun q => .imp_right fun main i t am V fin S top le => ?_
  obtain ⟨F, f, -, null⟩ := main i am V fin
  have rows := hasRows_rowModule (Language.Thick.coh 0 F)
  generalize (rowModuleFunctor _ _).obj (Language.Thick.coh 0 F) = M at f null rows
  have sub : S ⊆ {c | 1 • t - c ∈ i.A.nef} := by rwa [one_smul]
  exact ⟨M, rows, f.mono sub, fun s => le_zero_iff.1 ((Gauge.mono_left _ (Submodule.map_mono (LinearMap.ker_le_ker_comp _ (M.act t (q • t) s).hom))).trans
    (null ⟨t, sub top⟩ (q • t) s (by simp)).le)⟩

variable {P K : Type} [Divisors P] [GaussianFoundations.Laurent.OpField K] {d : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {Q Z : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}
  {S D : Set (Deg H)} {a b : Deg H} {η : ℝ}

variable (Q η a b) in
def Clear : Prop := ∃ s : Fin (d + 1) → 𝕐.all.Alg H, (∀ j, s j ∈ 𝕐.all.deg H (b - a)) ∧ Rk (⨅ j, (Q.act a b (s j)).hom.ker) ⊥ ≤ .ofReal η

theorem Clear.le {U ε} (c : Clear Q a b η) (l : ∀ s ∈ 𝕐.all.deg H (b - a), Rk (Submodule.map (Q.act a b s).hom U) ⊥ ≤ ε) : Rk U ⊥ ≤ (d + 1) * ε + .ofReal η := by
  obtain ⟨s, m, k⟩ := c
  refine (Rk.triangle ..).trans (add_le_add ?_ k)
  rw [← LinearMap.ker_pi, ← Rk.map_bot, ← Submodule.pi_univ_bot]
  refine le_trans (Rk.mono_left ?_) ((Rk.pi ..).trans_le ((Finset.sum_le_sum fun j _ => l _ (m j)).trans_eq (by simp)))
  rintro _ ⟨v, i, rfl⟩ j _; exact ⟨v, i, rfl⟩

variable (Q Z S) in
def Holds (k : Deg H → ENNReal) : Prop := ∃ N : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ), HasRows N ∧ (∃ p : Z ⟶ N, ∀ a, Function.Surjective (p.app a)) ∧
  ∃ g : Shadow Q N S, ∀ a, Function.Surjective (g.app a) ∧ Rk (g.app a).hom.ker ⊥ ≤ k a

theorem rows_quot (h : HasRows Q) (T : Generic.Part Q) : HasRows T.quot := fun a => by
  rw [elen_eq_top_bot, ← Submodule.range_mkQ (T.row a), ← Submodule.map_top, Gauge.map_bot]; exact Generic.Part.finite h _ _

set_option maxHeartbeats 800000 in
theorem holds_of {V M : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {X Y : Generic.Part V} {t ε} (rows : HasRows M) (e : Shadow (Y.mod X) M S) (top : t ∈ S)
    (last : Rk (e.app ⟨t, top⟩).hom.ker ⊥ ≤ ε) (clear : ∀ a ∈ S, Clear (Y.mod X) a t η) : Holds (Y.mod X) (Generic.Part.spanned Y.sub S).sub S fun _ => (d + 1) * ε + .ofReal η := by
  obtain ⟨J, onto, g, near⟩ := exists_image e top
  refine ⟨J.sub, J.finite_sub (rows_quot rows _), onto, g, fun a => (near a).imp_right fun k => (clear a a.2).le fun s m => (Rk.mono_left ?_).trans last⟩
  rintro _ ⟨v, z, rfl⟩; exact k v z s m

set_option maxHeartbeats 800000 in
theorem exists_holds (d : ℕ) [NeZero d] : ∃ q ≥ (1 : ℕ), ∀ {P K : Type} [Divisors P] [GaussianFoundations.Laurent.OpField K] [Algebra ℚ Kᵐᵒᵖ] {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H}
    {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {X Y : Generic.Part V} {S : Set (Deg H)} {t η}, (∀ a : Deg H, IsConvex a.1 → elen (V.obj a) ≠ ⊤) → t ∈ S → IsAmple (𝕐.all.rich H) t →
    Clear (Y.mod X) t (q • t) η → (∀ a ∈ S, IsConvex (t - a).1 ∧ Clear (Y.mod X) a t η) →
    Holds (Y.mod X) (Generic.Part.spanned Y.sub S).sub S fun _ => (d + 1) * .ofReal η + .ofReal η := by
  refine (exists_faithful d).imp fun q => .imp_right fun main P K _ _ _ 𝕏 𝕐 H V X Y S t η fin top am last clear => ?_
  have rows (c : Deg H) (m : IsConvex c.1) : elen ((Y.mod X).obj c) ≠ ⊤ := by
    rw [Generic.Part.elen_mod_obj]; exact ne_top_of_le_ne_top (fin c m) ((Gauge.mono _ le_top bot_le).trans (elen_eq_top_bot _).ge)
  have key (Q : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (rows : ∀ c : Deg H, IsConvex c.1 → elen (Q.obj c) ≠ ⊤) (last : Clear Q t (q • t) η) :
      ∃ M : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ), HasRows M ∧ ∃ e : Shadow Q M S, Rk (e.app ⟨t, top⟩).hom.ker ⊥ ≤ .ofReal η := by
    obtain ⟨M, rows, e, null⟩ := main ⟨𝕐.all.rich H, ⟨Kᵐᵒᵖ⟩⟩ am Q rows top (clear · · |>.1)
    exact ⟨M, rows, e, (last.le (ε := 0) fun s _ => by rw [← gauge_eq]; exact (null s).le).trans (by rw [mul_zero, zero_add])⟩
  obtain ⟨M, rows, e, null⟩ := key _ rows last
  exact holds_of rows e top null (clear · · |>.2)

open GaussianFoundations.Laurent Grand.Variety Matrix in
open GaussianFoundations.TestsBoundedBy (spare) in
set_option maxHeartbeats 1200000 in
theorem exists_spanning {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} (Γ : Bed H 𝕋) {V ι} (of : Γ.R.IsRowMatrixModel V ι) {Y : Generic.Part V} (odd : ∀ a ∈ S, Γ.G a ∧ Weak.Invariant ((Y.row a).map (ι a))) :
    ∃ (Δ : Bed H 𝕋) (ι : _), Δ.R.IsRowMatrixModel (Generic.Part.spanned Y.sub S).sub ι ∧ ∀ a, Δ.R.dim a ≤ Γ.R.dim a ∧ ∀ v ω, Hall Γ.R a v ω → Hall Δ.R a v ω := by
  obtain ⟨Δ, ι', -, shown, less⟩ := Γ.exists_shown of ((Generic.Part.spanned Y.sub S).ι ≫ Y.ι) fun b => by
    by_cases g : Γ.G b; swap; exact ⟨0, (absurd · g)⟩
    have inv : Weak.Invariant (((Generic.Part.spanned Y.sub S).row b).map (ι b ∘ₗ (Y.row b).subtype)) := fun t w m => by
      let U := ((Generic.Part.spanned Y.sub S).row b).map (ι b ∘ₗ (Y.row b).subtype)
      let Z : Submodule 𝕋.base.Cᵐᵒᵖ (Fin (Γ.n b) → 𝕋.base.C) := ⟨U.toAddSubmonoid.comap (DistribSMul.toAddMonoidHom _ (spare t)),
        fun c v k => show spare t • (c • v) ∈ U by
          rw [show spare t • (c • v) = MulOpposite.op (spare t • c.unop) • (spare t • v) from funext fun i => smul_mul' (spare t) (v i) c.unop]; exact U.smul_mem _ k⟩
      refine (Submodule.map_le_iff_le_comap.2 (iSup₂_le ?_) : U ≤ Z) m
      rintro ⟨n, i⟩ ⟨_, mem⟩ _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
      obtain ⟨s, m, rfl⟩ := Tests.Filtration.exists_of mem
      obtain ⟨w', o, e⟩ := (odd n i).2 t _ ⟨_, w.2, rfl⟩
      have val {s} (m : s ∈ 𝕐.all.sec ↑(b - n)) (w : Y.row (n)) : ι b ((Y.sub.act (n) b (𝕐.all.of (b - n) s)).hom w).1 = Γ.R.act _ b s *ᵥ ι _ w.1 := by
        rw [Y.act_sub (Tests.Filtration.of_mem ..)]; exact (of.comm (odd n i).1 g m _).symm
      refine ⟨_, (Generic.Part.spanned Y.sub _).keeps (Tests.Filtration.of_mem (F := 𝕐.all) (b - n) (t • s))
        ((Shadow.of (W := S) (𝟙 Y.sub)).le_gen ⊤ ⟨n, i⟩ (x := ⟨w', o⟩) trivial),
        (val (𝕐.hasSwaps.copy t m) _).trans (.trans ?_ (congrArg (spare t • ·) (val m w).symm))⟩
      rw [Γ.smul t m]; exact (congrArg _ e).trans (funext fun _ => by simp [mulVec, dotProduct, Finset.smul_sum])
    obtain ⟨Q, e⟩ := Weak.exists_odd_img (Rk.closed_closure _) inv.closure
    obtain ⟨B, reg, -⟩ := Mx.regular Q
    refine ⟨Q * B, fun _ => ?_⟩
    refine { ker := le_zero_iff.1 (le_trans ?_ (of.shows g).ker.le), fix := fun w => ?_, dense := le_zero_iff.1 ((Rk.mono_left (le_trans (by rw [Matrix.map_mul]; exact Mx.img_mul_le ..) e.le)).trans ?_) }
    · exact (Rk.anti_right (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)).le).trans (Rk.comap_le (((Generic.Part.spanned Y.sub _).ι ≫ Y.ι).app b).hom (ι b).ker ⊥)
    · obtain ⟨x, l⟩ := e.ge (Rk.le_closure _ ⟨_, w.2, rfl⟩)
      exact (congrArg _ l.symm).trans (.trans (by rw [Mx.lin_apply, mulVec_mulVec, ← Matrix.map_mul, reg]) l)
    · rw [Rk.closure_left]; refine le_of_eq (Rk.eq_zero ?_); rintro _ ⟨w, m, e⟩; exact ⟨⟨w, m⟩, e⟩
  exact ⟨Δ, ι', shown, less⟩

end FormsAsCovers.Summit.Prime.Rays
