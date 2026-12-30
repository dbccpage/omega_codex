import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Transport.TransferInvariants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.Main

noncomputable section
namespace FormsAsCovers.Summit.Products.Bridges
open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Products.Lat.BridgeTransfer

variable {P ι : Type} [Divisors P] {d R : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E D : Stage F} (c : Lat.Copy E D) {g e : Point} {n : ι} {a : Deg H}

def Still.copy (f : Still E) : Still D := fun n => ⟨fun a => ModuleCat.ofHom ((c.hom (still (f n))).app a a), fun a b x =>
  ModuleCat.hom_ext (LinearMap.ext ((c.hom (still (f n))).comm (add_zero a) (add_zero b) x))⟩

theorem Still.copy_app (f : Still E) (p : IsConvex a.1) : ((f.copy c n).app a).hom = c.lim n a a ((f n).app a).hom := by
  have k := c.app (still (f n)) p (by simpa)
  rwa [add_zero, still_app] at k

theorem Splits.copy {π : Still E} {Λ} (h : Splits π Λ R) : Splits (π.copy c) (Λ · |>.copy c) R := by
  refine ⟨fun n a p v => ?_, h.separate.mono fun n ⟨z, m, ne, k⟩ => ⟨z, m, ne, fun a p v => ?_⟩⟩
  · have e := c.comp p p ((π n).app a).hom ((π n).app a).hom
    rw [show ((π n).app a).hom ∘ₗ ((π n).app a).hom = ((π n).app a).hom from LinearMap.ext (h.idem n a p), ← π.copy_app c p] at e
    exact congr($e v).symm
  · have e : ∑ l ∈ .range (R + 1), z l • ((Λ l n).app a).hom = m • ((π n).app a).hom := LinearMap.ext fun v => (LinearMap.sum_apply ..).trans (k a p v)
    replace e := congrArg (c.lim n a a) e
    simp only [map_sum, map_zsmul, ← Still.copy_app c _ p] at e
    exact (LinearMap.sum_apply ..).symm.trans congr($e v)

theorem takes_still {f : Still E} {f' : Still D} (h : ∀ n (a : Deg H), IsConvex a.1 → (c.level n).Takes a a ((f n).app a).hom ((f' n).app a).hom) : c.Takes f.endo f'.endo :=
  ⟨rfl, fun {n a b} p _ e => by
    obtain rfl : a = b := (add_zero a).symm.trans e
    change (c.level n).Takes a a ((still _).app a a) ((still _).app a a)
    rw [still_app, still_app]; exact h n a p⟩

theorem takes_side (f : Still E) (i) : c.Takes (side f i).endo (side (f.copy c) i).endo := takes_still c fun n a p => by
  have t : (c.level n).Takes a a ((f n).app a).hom ((f.copy c n).app a).hom := f.copy_app c p ▸ (c.level n).takes_lim p p _
  have one : (c.level n).Takes a a .id .id := ⟨p, p, rfl, rfl⟩
  cases i; exacts [t, one.sub t]

theorem sits_pow (u : E.Endo e) (p : g.Pos) (m m') : letI I := (((c.endo u).pow m').pow m).map (.principal ⊤); Sits (g + e) I (((c.corner.pow m').pow m).map I) := by
  rw [Endo.map_principal, Endo.map_principal]
  refine excess_principal_le_of_eventually ((Frame.Tiny.above (a := F.deg (g + e) - u.shift) u.near.neg.congr p).isConvex.mono fun n p => (relLength_eq_zero_of_le ?_).trans_le (zero_mul _).ge)
  obtain ⟨a, k⟩ : ∃ a, a + u.shift n = F.deg (g + e) n := ⟨_, sub_add_cancel ..⟩
  have q := k ▸ F.convex_deg _ n
  rw [Pi.sub_apply, ← k, add_sub_cancel_right] at p
  rw [← k]
  refine fun v mem => (Shifted.map_apply _ (show a + u.shift n + F.deg 0 n = _ by simp) _).ge ⟨v, mem, ?_⟩
  obtain ⟨v, -, rfl⟩ := ((((((c.endo u).pow m').pow m).u n).map_apply (a := a) (b := a + u.shift n) rfl _).le mem)
  exact funext₂ fun i j => congr($(c.isCorner.app q) ((c.hom (u.u n)).app a _ (v i j))).trans
    congr($((c.app (u.u n) p q).trans ((c.level n).takes_hom _ p q rfl).right) (v i j)).symm

variable [NeZero d] {K : Rounding F.first} {K' : Rounding F.second}

theorem twin_principal_pow_sup_bot (u : E.Endo e) (flat : e .slow = 0) (has : (K.both K' E).Has g) : Twin (c.both K K') (g + e) (.principal (((u.push ⊤).pow _).pow _) ⊔ (K.both K' E).bot)
    (.principal ((((c.endo u).push ⊤).pow _).pow _) ⊔ (K.both K' D).bot) := by
  have m := c.maps_both K K'
  have t := (Copy.Tracks.principal (Copy.Holds.top has.pos)).map (((c.takes_endo u).pow K'.toMult).pow K.toMult)
  have isDef {E} (u : Endo E e) (has : (K.both K' E).Has g) : (K.both K' E).Def (g + e) (((u.pow _).pow _).map (.principal ⊤) ⊔ (K.both K' E).bot) := by
    rw [Order.Ideal.principal_top]; exact .map flat (by exact ⟨u, rfl⟩) (.top has)
  have eq {E} (u : Endo E e) : (.principal (((u.push ⊤).pow _).pow _) : (K.on (K'.on E)).Part) = ((u.pow _).pow _).map (.principal ⊤) := by
    rw [Endo.map_principal, Endo.pow_push, Endo.pow_push, Sub.pow_top, Sub.pow_top]
  rw [eq, eq]
  refine ⟨isDef u has, isDef _ (m.has has), .trans ⟨(sits_pow c u has.pos _ _).sup (.of_le le_rfl), (t.sits m.corner).sup (.of_le le_rfl)⟩
    (Flight.Same.of ((m.gap_corner (isDef u has) t).trans (gap_eq_zero.2 ⟨.of_le le_rfl, .of_le le_rfl⟩))).symm⟩

theorem IsFormal.copy {b : Bridge (K.both K' E) R e} (h : IsFormal K K' g b) :
    ∃ b', IsFormal K K' g b' ∧ BridgeTransferCompat (c.both K K') b b' ∧ ∀ o, Twin (c.both K K') (g + o) b.roof b'.roof := by
  obtain @⟨full, π, Λ, R, R', β, e, _, h, w, u, le, rfl, flat, has, rfl⟩ := h
  have m := c.maps_both K K'
  have side f i := (((takes_side c f i).pow K'.toMult).pow K.toMult).bears
  have scalar j := (((c.pow K'.toMult).pow K.toMult).takes_monomial (some ⟨_, val_scalars full R w j⟩)).bears
  have k : BridgeTransferCompat (c.both K K') (h.both full K K' w (u.push ⊤)) ((h.copy c).both full K K' w ((c.endo u).push ⊤)) := by
    refine ⟨fun i => moves m ?_ rfl (Bridge.op_π ..) (Bridge.op_π ..), fun i => moves m ?_ rfl (Bridge.op_γ ..) (Bridge.op_γ ..), ?_⟩
    · cases i; exacts [side π false, side π true]
    · induction i using Fin.cases with
      | zero => exact scalar R
      | succ l =>
        exact (side (Λ l) false).comp (scalar (R + l)) (zero_add _) (map_move (scalars full _ R w (R + l)) (((Λ l).pow _).pow _))
          (map_move (scalars full _ R w (R + l)) ((((Λ l).copy c).pow _).pow _))
    · rintro v _ ⟨y, rfl, unit, k⟩
      exact ⟨y _, ⟨y, rfl, unit, k⟩, moves m (k _) rfl (m.fine.scalar _) (m.fine'.scalar _)⟩
  exact ⟨_, .mk full (h.copy c) w (c.endo u) le rfl flat (m.has has) rfl, ⟨k.π, fun i => k.γ (.ofNat _ i), k.fixed⟩, fun o => (twin_principal_pow_sup_bot c u flat (has.add o)).cast (add_right_comm ..)⟩

end FormsAsCovers.Summit.Products.Bridges
