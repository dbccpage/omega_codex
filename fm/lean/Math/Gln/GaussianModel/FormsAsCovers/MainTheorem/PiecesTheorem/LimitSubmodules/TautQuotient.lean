import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.TwoSidedThickModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.ProportionalSpans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.PreparationStep
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.PowerFamilies

noncomputable section
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Yoneda (len mass Rk_finite)
open Products (power GradedSubmodules Shifted)

variable {P α β : Type} [Divisors P] [Fintype α] [Fintype β] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M Q : Y.Mod H} {w : ℝ} {e : Deg H} {N Z : GradedSubmodules M}

def defect (N : GradedSubmodules M) (a b x) := Rk (N.1 b) ((N.1 a).map (M.act a b x).hom)

def kernel (N : GradedSubmodules M) (a b x) := Rk ((N.1 b).comap (M.act a b x).hom) (N.1 a)

def TendsToZeroOnNarrowUnits (f : Deg H → Deg H → Y.all.Alg H → ENNReal) : Prop := ∀ a : Deg H, Tendsto (fun t : _ × _ × _ => f (t.1 + a) (t.2.1 + a) (Y.all.of (t.2.1 - t.1) t.2.2)) (Y.slight H) (𝓝 0)

theorem TendsToZeroOnNarrowUnits.le_add {f g k : Deg H → Deg H → Y.all.Alg H → ENNReal} (p : TendsToZeroOnNarrowUnits f) (q : TendsToZeroOnNarrowUnits g) (e) (l : ∀ a b x, k a b x ≤ f (a + e) (b + e) x + g a b x) : TendsToZeroOnNarrowUnits k := fun a =>
  tendsto_nhds_bot_mono' (by simpa using (p (a + e)).add (q a)) fun _ => (l ..).trans_eq (by simp only [add_assoc])

def HasSmallDefect (N : GradedSubmodules M) : Prop := TendsToZeroOnNarrowUnits (defect N)

section
variable (h : IsTaut M)
include h

theorem tendsToZeroOnNarrowUnits_both : HasSmallDefect (⊤ : GradedSubmodules M) ∧ TendsToZeroOnNarrowUnits (kernel (⊥ : GradedSubmodules M)) := by
  have := h.space
  have k : TendsToZeroOnNarrowUnits fun a b x => kernel (⊥ : GradedSubmodules M) a b x + defect (⊤ : GradedSubmodules M) a b x := fun a => (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal (h.slight a)).congr fun t => by
    rw [loss, ← ENNReal.toReal_add (Rk_finite _ _) (Rk_finite _ _), ENNReal.ofReal_toReal (by simp [Rk_finite]), mul, add_sub_add_right_eq_sub, ← Submodule.map_top]; rfl
  exact ⟨k.le_add k 0 fun _ _ _ => le_add_left le_add_self, k.le_add k 0 fun _ _ _ => le_add_left le_self_add⟩

theorem isCalm_iff : HasSmallDefect N ↔ TendsToZeroOnNarrowUnits (kernel N) := ⟨fun k => (tendsToZeroOnNarrowUnits_both h).2.le_add k 0 fun a b x => by
    rw [add_zero, add_zero, add_comm]
    refine (Rk.triangle _ (((N.1 a).map (M.act a b x).hom).comap (M.act a b x).hom) _).trans (add_le_add (Rk.comap_le ..) ?_)
    rw [Submodule.comap_map_eq, Rk.self_sup]; exact Rk.anti_right bot_le,
  fun k => (tendsToZeroOnNarrowUnits_both h).1.le_add k 0 fun a b x => by
    rw [add_zero, add_zero]
    refine (Rk.triangle _ (((N.1 b).comap (M.act a b x).hom).map (M.act a b x).hom) _).trans (add_le_add ?_ (Rk.map_le ..))
    rw [Submodule.map_comap_eq, Rk.inf_self]; exact Rk.mono le_top (Submodule.map_top _).le⟩

theorem HasSmallDefect.comap (k : HasSmallDefect N) (u : Shifted M e) : HasSmallDefect (u.comap N) := (isCalm_iff h).2 <| ((isCalm_iff h).1 k).le_add k e fun a b x => le_add_right <|
  le_trans (Rk.mono_left fun v m => by exact (congrArg (· ∈ N.1 (b + e)) (u.comm (a := a) (b := b) rfl rfl x v)).mp m) (Rk.comap_le (u.app a (a + e)) ..)

theorem HasSmallDefect.inf (p : HasSmallDefect N) (q : HasSmallDefect Z) : HasSmallDefect (N ⊓ Z) :=
  (isCalm_iff h).2 <| ((isCalm_iff h).1 p).le_add ((isCalm_iff h).1 q) 0 fun a b x => by rw [add_zero, add_zero]; exact Rk.inf_inf ((N.1 b).comap (M.act a b x).hom) ((Z.1 b).comap (M.act a b x).hom) (N.1 a) (Z.1 a)

end

theorem isCalm_bot : HasSmallDefect (⊥ : GradedSubmodules M) := fun _ => tendsto_const_nhds.congr fun _ => (Rk.eq_zero bot_le).symm

theorem HasSmallDefect.sup (p : HasSmallDefect N) (q : HasSmallDefect Z) : HasSmallDefect (N ⊔ Z) := p.le_add q 0 fun a b x => by
  rw [add_zero, add_zero]; exact (Rk.anti_right (Submodule.map_sup ..).ge).trans (Rk.sup_sup ..)

theorem HasSmallDefect.map (k : HasSmallDefect N) (u : Shifted M e) : HasSmallDefect (u.map N) := k.le_add k (-e) fun a b x => le_add_right <| by
  rw [← sub_eq_add_neg, ← sub_eq_add_neg]
  refine le_trans (Rk.anti_right ?_) (Rk.map_le (u.app (b - e) b) ..)
  rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨_, ⟨v, m, rfl⟩, (u.comm (sub_add_cancel ..) (sub_add_cancel ..) x v).symm⟩

theorem HasSmallDefect.quot (k : HasSmallDefect N) (h : IsTaut M) (fg : ∀ a, (N.1 a).FG) : IsTaut (Y := Y) (GradedSubmodules.quot N) := by
  have := h.space
  refine ⟨⟨fun a => (saturated_iff_fg.2 (fg a)).isLat, fun a => (h.isOver a).quot (GradedSubmodules.proj N) (Rk.eq_zero (N.1 a).range_mkQ.ge)⟩, fun a => ?_⟩
  have t := ((ENNReal.tendsto_toReal (by simp)).comp ((isCalm_iff h).1 k a)).add ((ENNReal.tendsto_toReal (by simp)).comp ((tendsToZeroOnNarrowUnits_both h).1 a))
  refine squeeze_zero (fun _ => by unfold loss; positivity) (fun t => ?_) (by simpa using t)
  rw [loss, mul, add_sub_add_right_eq_sub]
  refine add_le_add (ENNReal.toReal_mono (Rk_finite _ _) ?_) (ENNReal.toReal_mono (Rk_finite _ _) ?_) <;> refine (Rk.comap_eq (Submodule.mkQ_surjective _) ..).ge.trans ?_
  · exact Rk.mono (fun _ => (Submodule.Quotient.mk_eq_zero _).1) (Submodule.ker_mkQ _).ge
  · exact Rk.mono le_top (by rintro _ ⟨v, -, rfl⟩; exact ⟨Submodule.Quotient.mk v, rfl⟩)

theorem len_quot {p : ∀ a, Module.End Y.Cᵐᵒᵖ (M.obj a)} (e : ∀ a, (p a).ker = N.1 a) (a : α → Deg H) (b : β → Deg H) (s) :
    blockRank (GradedSubmodules.quot N) a b (fun j i => Y.all.of (b j - a i) (s j i)) = len (sectionBlockMap p a b s) := by
  rw [blockRank, len, Rk.range_left, Rk.range_left, ← Rk.comap_eq (f := .piMap fun i => (N.1 (a i)).mkQ) (.piMap fun _ => Submodule.mkQ_surjective _)]
  refine congrArg (fun Z => (Rk ⊤ Z).toReal) (SetLike.ext fun v => funext_iff.trans (.trans (forall_congr' fun j => .trans ?_ (SetLike.ext_iff.1 (e (b j)) _).symm) funext_iff.symm))
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, LinearMap.sum_apply, map_sum]; exact Eq.congr_left (LinearMap.sum_apply ..)

theorem exists_multiple (h : IsTaut M) (p : 0 < w) : ∃ Q, IsMultiple w M Q ∧ IsTaut Q := by
  have := h.space
  obtain ⟨n, l⟩ := exists_nat_ge w
  have plain := Products.Lat.isPlain_power (Fin n) h.1
  obtain ⟨Q, m, space, lies⟩ := Over.exists_multiple (plain.isOver · |>.finite) (div_nonneg p.le n.cast_nonneg) (div_le_one_of_le₀ l n.cast_nonneg)
  replace m : IsMultiple w M Q := fun α β _ _ a b x => by
    let e {ι : Type} (M : ι → ModuleCat.{0} Y.Cᵐᵒᵖ) : (∀ i, Fin n → M i) ≃ₗ[Y.Cᵐᵒᵖ] Fin n → ∀ i, M i := ⟨⟨⟨Function.swap, fun _ _ => rfl⟩, fun _ _ => rfl⟩, Function.swap, fun _ => rfl, fun _ => rfl⟩
    rw [m, show blockRank (power M (Fin n)) a b x = len (.piMap fun _ : Fin n => Model.block M a b x) from Yoneda.len_congr (e (M.obj <| a ·)) (e (M.obj <| b ·))
      fun v => funext₂ fun k j => by simp [e, Model.block, Function.swap], Yoneda.len_piMap, Fin.sum_const, nsmul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (p.trans_le l).ne']; rfl
  exact ⟨Q, m, h.of_reach ⟨space, fun a => lies a (plain.isOver a)⟩ m.reach⟩

theorem Lim.Fills.Rk_eq [∀ a, IsLat Y.C (M.obj a)] {V : Wide Y H} {J : Lim M V} {a Z Z'} (h : J.Fills (a := a) Z Z') : (Rk ⊤ Z').toReal = (Rk ⊤ Z).toReal := by
  obtain ⟨p, Q, s, rfl, rfl⟩ := h.exists_ker
  obtain ⟨U, e, t⟩ := J.map (a := fun _ : Unit => a) (b := fun _ : Unit => a) fun _ => p.compLeft _
  rw [LinearMap.ker, LinearMap.ker, ← Rk.range_left, ← Rk.range_left]
  refine (Yoneda.len_congr (f := U) (g := Q) (.funUnique ..) (.funUnique ..) fun x => ?_).symm.trans
    ((tendsto_nhds_unique t tendsto_const_nhds).trans (Yoneda.len_congr (g := p) (.funUnique ..) (.funUnique ..) fun _ => rfl))
  obtain ⟨v, k⟩ := J.onto a (x ())
  rw [show x = fun _ => J.vec a v from funext fun _ => k.symm]; exact (s v).trans (e (fun q _ => v q) ()).symm

variable (L : Flat fun _ => M)

set_option maxHeartbeats 800000 in
open Products.Rough in
def spreadLim (big : X.IsBig H) (h : IsTaut M) : Lim M (wide L) where
  vec := limVec L
  onto _ := L.lim_surjective
  act m k := Free.act_lim L m k
  map {α β} _ _ a b u := by
    classical
    have := h.space
    obtain ⟨U, k⟩ := exists_sends 0 L big h.thick
    obtain ⟨u, rfl⟩ : ∃ t : _ → ∀ j i, M.obj (a i) ⟶ M.obj (b j), (fun q => .pi fun j => ∑ i, (t q j i).hom ∘ₗ .proj (φ := (M.obj <| a ·)) i) = u :=
      ⟨fun q j i => ModuleCat.ofHom (.proj (φ := (M.obj <| b ·)) j ∘ₗ u q ∘ₗ .single _ (M.obj <| a ·) i), funext fun q => LinearMap.ext fun v => funext fun j => by
        conv_rhs => rw [← Finset.univ_sum_single v, map_sum, Finset.sum_apply]
        exact LinearMap.sum_apply ..⟩
    refine ⟨.pi fun j => ∑ i, (U.lim _ _ (u · j i)).hom ∘ₗ .proj (φ := ((spread L.mod).obj <| a ·)) i, fun v j => ?_, U.rank u⟩
    refine (LinearMap.sum_apply ..).trans ((Finset.sum_congr rfl fun i _ => k _ _ (u · j i) (v · i)).trans ((map_sum ..).symm.trans (congrArg _ (funext fun q => ?_))))
    rw [Finset.sum_apply, LinearMap.pi_apply, LinearMap.sum_apply]; rfl

set_option maxHeartbeats 800000 in
def plainLim (big : X.IsBig H) (h : IsTaut M) : Lim M L.wide where
  vec := L.lim
  onto _ := L.lim_surjective
  act m k := Free.act_lim L m k
  map {α β} _ _ a b u := by
    classical
    have := h.space
    obtain ⟨U, k⟩ := Products.Roofs.exists_flat (n₀ := 0) L big h.thick 1
    replace k (a b u v) : U.lim a b u (L.lim a v) = L.lim b fun q => u q (v q) := (congrArg _ (Free.act_one ..).symm).trans ((k a b u v).trans (Free.act_one ..))
    obtain ⟨u, rfl⟩ : ∃ t : _ → ∀ j i, M.obj (a i) ⟶ M.obj (b j), (fun q => .pi fun j => ∑ i, (t q j i).hom ∘ₗ .proj (φ := (M.obj <| a ·)) i) = u :=
      ⟨fun q j i => ModuleCat.ofHom (.proj (φ := (M.obj <| b ·)) j ∘ₗ u q ∘ₗ .single _ (M.obj <| a ·) i), funext fun q => LinearMap.ext fun v => funext fun j => by
        conv_rhs => rw [← Finset.univ_sum_single v, map_sum, Finset.sum_apply]
        exact LinearMap.sum_apply ..⟩
    refine ⟨.pi fun j => ∑ i, (U.lim _ _ (u · j i)).hom ∘ₗ .proj (φ := (L.mod.obj <| a ·)) i, fun v j => ?_, U.rank u⟩
    refine (LinearMap.sum_apply ..).trans ((Finset.sum_congr rfl fun i _ => k _ _ (u · j i) (v · i)).trans ((map_sum ..).symm.trans (congrArg _ (funext fun q => ?_))))
    rw [Finset.sum_apply, LinearMap.pi_apply, LinearMap.sum_apply]; rfl

end FormsAsCovers.Summit.Prime.Ends
