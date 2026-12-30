import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Twist.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor)
open Shear (tw)
open scoped NNReal ENNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
variable {ι G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r N K : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r}
  {A : Rich 𝔸} {η δ : ℝ}

section
variable {R : Type} [Ring R] [BigLength R] {V W : GrMod 𝒜 (ModuleCat.{0} R)} {κ : Kind 𝒜} {h a b : G} {k : ℕ} {X Y : Part V}

theorem IsWeak.twisted (w : IsWeak A κ h V) (nef : b ∈ A.nef) : IsWeak A κ h (V.twist b) where
  finite m := w.finite (add_mem m nef)
  solid m := w.solid (add_mem m nef)
  compact d t _ m k := w.compact (d · + b) t (add_mem m nef) fun i => add_mem (k i) nef
  unit m y o e := w.unit (add_mem m nef) y o (by rw [← e, add_right_comm])
  kill {c} m y o k := show V.act (c + b) (c + y.g + b) y.x = 0 by rw [add_right_comm]; exact w.kill (add_mem m nef) y o (add_right_comm c y.g b ▸ add_mem k nef)
  thick {c ε} m p := (w.thick (add_mem m nef) p).mono fun θ k s u o => show Robustness.Hodge.kernelCokernelLength₂ V (c + b) (c + θ • h + b) s ≤ ε by rw [add_right_comm]; exact k s u o
  central := w.central

def Part.twisted (X : Part V) (b : G) : Part (V.twist b) := ⟨fun a => X.row (a + b), fun _ _ _ m => X.keeps (by rwa [add_sub_add_right_eq_sub])⟩

theorem Part.mod_twisted (Y X : Part V) (b) : (Y.twisted b).mod (X.twisted b) = (Y.mod X).twist b := by
  refine (GrMod.mk.injEq ..).mpr ⟨rfl, heq_of_eq (funext₂ fun a c => AddMonoidHom.ext <| DirectSum.Decomposition.inductionOn 𝒜 (by simp only [map_zero]) (fun {g} x => ?_)
    fun x y p q => by rw [map_add, map_add, p, q])⟩
  obtain e | e := eq_or_ne (g + a) c
  · have m : x.1 ∈ 𝒜 (c - a) := by rw [← e, add_sub_cancel_right]; exact x.2
    exact (Part.act_mod m).trans (Part.act_mod (Y := Y) (X := X) (a := a + b) (b := c + b) (by rwa [add_sub_add_right_eq_sub])).symm
  exact (((Y.twisted b).mod (X.twisted b)).act_of_ne x.2 e).trans (((Y.mod X).twist b).act_of_ne x.2 e).symm

theorem koszul_twisted (𝔹 : Axes 𝒜 r) : koszul 𝔹 (V.twist b) a = koszul 𝔹 V (a + b) := sum_congr rfl fun _ _ => by rw [Robustness.Hodge.homol_twist, add_right_comm]

theorem Part.IsSteady.twisted (k : X.IsSteady A κ) (nef : b ∈ A.nef) : (X.twisted b).IsSteady A κ := fun y o a m =>
  show (X.row (a + b)).map (V.act (a + b) (a + y.g + b) y.x).hom = X.row (a + y.g + b) by rw [add_right_comm]; exact k o (add_mem m nef)

theorem Part.IsSteady.both (x : X.IsSteady A κ) (y : Y.IsSteady A κ) (w : IsWeak A κ h V) : (X ⊓ Y).IsSteady A κ := fun u o _ m =>
  (Submodule.map_inf _ (w.unit m u o rfl).1).trans (congrArg₂ _ (x o m) (y o m))

theorem Part.IsSteady.gauge_le {u} (x : X.IsSteady A κ) (y : Y.IsSteady A κ) (o : u ∈ κ.unit) (nef : u.g ∈ A.nef) (m : a ∈ A.nef) (j : ℕ) :
    𝔤 (Y.row (a + j • u.g)) (X.row _) ≤ 𝔤 (Y.row a) (X.row a) := by
  induction j with
  | zero => rw [zero_nsmul, add_zero]
  | succ j ih => have k := add_mem m (nsmul_mem nef j); rw [succ_nsmul, ← add_assoc, ← x o k, ← y o k]; exact (QuaternionForms.Gauge.map_le ..).trans ih

theorem window_add (le : K + k ≤ N) : a ∈ window κ h K → a + k • h ∈ window κ h N := fun ⟨n, m, e⟩ =>
  ⟨n + k, by simp at m ⊢; omega, e.imp (fun e => by rw [e, add_nsmul]) <| .imp fun _ => .imp_right fun e => by rw [e, add_nsmul, sub_add_eq_add_sub]⟩

theorem Casts.twisted (c : Casts V W κ h N η) (le : K + k ≤ N) : Casts (V.twist (k • h)) (W.twist (k • h)) κ h K η :=
  let ⟨f, l⟩ := c.near
  ⟨fun m => c.finite (window_add le m), ⟨fun a => f.app ⟨_, window_add le a.2⟩, fun a b _ m => f.comm ⟨_, window_add le a.2⟩ ⟨_, window_add le b.2⟩ (by simpa using m)⟩, fun n m =>
    have o : n + k ∈ Icc 1 N := by simp at m ⊢; omega
    (congrArg (fun a => error (f.app a)) (Subtype.ext (add_nsmul h n k) : rung o = ⟨_, window_add le (rung m).2⟩)).ge.trans (l _ o)⟩

theorem Casts.fewer (c : Casts V W κ h N η) (le : K ≤ N) : Casts V W κ h K η :=
  have sub : window κ h K ⊆ window κ h N := fun _ => Exists.imp fun _ => And.imp_left (Icc_subset_Icc_right le ·)
  let ⟨f, l⟩ := c.near; ⟨(c.finite <| sub ·), f.mono sub, fun n m => l n (Icc_subset_Icc_right le m)⟩

theorem IsNear.fewer {M} {Q : 𝔸.Mod R} (n : IsNear κ h N M Q η) (le : K ≤ N) : IsNear κ h K M Q η :=
  let ⟨Z, u, v, l⟩ := n.roof; ⟨n.has, ⟨Z, u, v, fun j m => l j (Icc_subset_Icc_right le m)⟩, fun j m => n.irreg j (Icc_subset_Icc_right le m)⟩

theorem has_twisted [Algebra ℚ R] {Q : 𝔸.Mod R} (am : IsAmple A h) (k : κ.Has h Q) (g) : κ.Has h ((tw 𝔸 R g).obj Q) :=
  have l := loose_tw am k.loose g; ⟨l.thick, fun _ m => kills_iff.1 (Tests.Mods.kills_twist_obj.2 (kills_iff.2 (k.kill _ m))), l.unit⟩

theorem IsNear.twisted [Algebra ℚ R] {M} {Q : 𝔸.Mod R} (n : IsNear κ h N M Q η) (am : IsAmple A h) (le : K + k ≤ N) : IsNear κ h K (M.twist (k • h)) ((tw 𝔸 R (k • h)).obj Q) η := by
  obtain ⟨⟨Z, u, v, l⟩, ⟨e⟩⟩ := And.intro n.roof (show Nonempty (coh 0 ((tw 𝔸 R (k • h)).obj Q) ≅ (coh 0 Q).twist (k • h)) from Rate.Fast.rows_tw 0 _ Q)
  have mem {j} (m : j ∈ Icc 1 K) : j + k ∈ Icc 1 N := by simp at m ⊢; omega
  have inv {M : GrMod 𝒜 (Spaces R)} {a b} (i : κ.Inverts M (a + b)) : κ.Inverts (M.twist b) a := fun y o =>
    show IsIso (M.act (a - y.g + b) (a + b) y.x) by rw [sub_add_eq_add_sub]; exact i y o
  have has := has_twisted am n.has (k • h)
  refine ⟨has, ⟨_, (GrMod.twistF 𝒜 _ (k • h)).map u, (GrMod.twistF 𝒜 _ (k • h)).map v ≫ e.inv, fun j m => ?_⟩, fun j m => ?_⟩
  · specialize l _ (mem m); rw [add_nsmul] at l
    refine ⟨⟨inv l.1.1, inv l.1.2.1, has.inverts _⟩, l.2.1, le_of_eq_of_le ?_ l.2.2⟩
    have : IsIso (e.inv.app (j • h)) := ((GrMod.eval _ _ _).mapIso e).isIso_inv
    rw [isoError_eq, isoError_eq, GrMod.comp_app, rank_comp_mono, ← len_congr (asIso (e.inv.app (j • h)))]
  exact le_of_eq_of_le (congrArg₂ (· - ·) (Tests.Mods.row_tw ..) (len_congr ((GrMod.eval _ _ _).mapIso e))) (add_nsmul h j k ▸ n.irreg _ (mem m) : Frame.irreg Q _ ≤ η)

theorem casts_central {b' : G} (y : Form 𝒜) (e : b + y.g = b') (fin : ∀ a ∈ window κ h K, elen (V.obj (a + b)) ≠ ∞) (iso : ∀ a ∈ window κ h K, IsIso (V.act (a + b) (a + b') y.x)) :
    Casts (V.twist b) (V.twist b') κ h K 0 := by
  have mem (a) : y.x ∈ 𝒜 (a + b' - (a + b)) := by rw [add_sub_add_left_eq_sub, ← e, add_sub_cancel_left]; exact y.mem
  refine ⟨fin _, ⟨fun a => V.act (a + b) (a + b') y.x, fun a c s m => ?_⟩, fun n m => ?_⟩
  · exact (act_comp V (a := a + b) (b := c + b) (by simpa using m) ..).symm.trans ((congrArg _ (Subring.mem_center_iff.1 y.cen.2 s).symm).trans (act_comp V (mem a) ..))
  have := iso _ (rung m).2
  change error (V.act (n • h + b) (n • h + b') y.x) ≤ 0
  rw [error, imageLength_of_epi, objectLength_congr (asIso (V.act (n • h + b) (n • h + b') y.x)), two_mul, sub_self]

theorem casts_sub {Z : Part V} (le : Z ≤ Y) (fin : ∀ a ∈ window κ h K, 𝔤 (Y.row (a + b)) ⊥ ≠ ∞) (near : ∀ n ∈ Icc 1 K, (𝔤 (Y.row (n • h + b)) (Z.row _)).toReal ≤ η) :
    Casts ((Z.mod ⊥).twist b) ((Y.mod ⊥).twist b) κ h K η := by
  refine ⟨fun m => (Part.elen_mod_obj ..).trans_ne (ne_top_of_le_ne_top (fin _ m) (QuaternionForms.Gauge.mono _ (le _) le_rfl)), .of ((GrMod.twistF 𝒜 _ b).map (Part.hom le le_rfl)), fun n m => ?_⟩
  specialize fin _ (rung m).2; specialize near n m
  change error (Part.step (X := ⊥) (X' := ⊥) (𝟙 (V.obj (n • h + b))) (le _) le_rfl) ≤ η
  have sum := (Grand.ParametrisedFamilies.gauge R).add_of_le (le (n • h + b)) bot_le
  rw [error, Part.elen_mod_obj, Part.elen_mod_obj, Part.erank_step, ModuleCat.hom_id, Submodule.map_id]
  have := ENNReal.toReal_add (ENNReal.add_ne_top.1 (sum.trans_ne fin)).1 (ENNReal.add_ne_top.1 (sum.trans_ne fin)).2
  rw [sum] at this; change _ + (𝔤 _ ⊥).toReal - 2 * _ ≤ η; erw [this]; linarith!

end

namespace Weak
variable {𝒰 : Ultrafilter ι} {L : ι → Stage r} (M : Weak N 𝒰 L)

theorem nef_y (i) : (M.y i).g ∈ (L i).A.nef := (M.small i).unit _ (.inl rfl)

theorem bijective_pow (i) {a b} (m : a ∈ (L i).A.nef) (j : ℕ) (e : a + j • (M.y i).g = b) : Function.Bijective ((M.V i).act a b ((M.y i).x ^ j)) ∧
    ∀ {X : M.Parts}, M.Steady X → ((X i).row a).map ((M.V i).act a b ((M.y i).x ^ j)).hom = (X i).row b := by
  induction j generalizing b with
  | zero => obtain rfl : a = b := by simpa using e
            simp only [pow_zero, GrMod.act_one]; exact ⟨Function.bijective_id, fun _ => Submodule.map_id _⟩
  | succ j ih =>
    rw [succ_nsmul, ← add_assoc] at e; subst e
    have k := add_mem m (nsmul_mem (M.nef_y i) j)
    rw [pow_succ', act_comp (M.V i) (b := a + j • (M.y i).g) (by rw [add_sub_cancel_left]; exact SetLike.pow_mem_graded j (M.y i).mem)]
    exact ⟨((M.weak i).unit k _ (.inl rfl) rfl).comp (ih rfl).1, fun x => (Submodule.map_comp ..).trans ((congrArg _ ((ih rfl).2 x)).trans (x i (.inl rfl) k))⟩

abbrev twisted (k : ℕ) : Weak N 𝒰 L := { M with
  V i := (M.V i).twist (k • (M.𝔹 i).h)
  weak i := (M.weak i).twisted (nsmul_mem (M.nef i) k)
  bounded n := (M.bounded (n + k)).imp fun _ l i => by have := l i; rwa [add_nsmul] at this
  socle {n} j one := (M.socle (n := n + k) j (by omega)).congr fun i => by
    change _ = 𝔤 (⨅ l, ((M.V i).act (n • (M.𝔹 i).h + k • (M.𝔹 i).h) (n • (M.𝔹 i).h + j • (M.𝔹 i).h + k • (M.𝔹 i).h) ((M.𝔹 i).x l ^ j)).hom.ker) ⊥
    rw [add_right_comm, add_nsmul]
  deep {n ε} one pos := ((M.deep (n := n + k) (by omega) pos).and self_mem_nhdsWithin).mono fun θ ⟨l, (θ0 : 0 < θ)⟩ => l.mono fun i l s u m => le_trans (by
    have e : n • (L i).h + k • (M.𝔹 i).h + (k * M.w i) • (M.y i).g = (n + k) • (L i).h := by rw [← M.eq i]; module
    have mem {a b} (e : a + (k * M.w i) • (M.y i).g = b) : (M.y i).x ^ (k * M.w i) ∈ (L i).𝒜 (b - a) := by rw [← e, add_sub_cancel_left]; exact SetLike.pow_mem_graded _ (M.y i).mem
    refine ((Grand.ParametrisedFamilies.gauge _).map_eq (M.bijective_pow i (add_mem (nsmul_mem (L i).ample.nef n) (nsmul_mem (M.nef i) k)) _ e).1.1 _ ⊥).ge.trans
      (QuaternionForms.Gauge.mono _ ?_ bot_le)
    rintro _ ⟨v, zero, rfl⟩
    have comm := (act_comp (M.V i) (mem e) ((n + k) • (L i).h + θ • (L i).h) s).symm.trans <| (congrArg _ (Subring.mem_center_iff.1 ((M.y i).cen ^ (k * M.w i)).2 s)).trans
      (act_comp (M.V i) (b := n • (L i).h + θ • (L i).h + k • (M.𝔹 i).h) (by simpa using m) _ _)
    exact congr($comm v).trans ((congrArg _ zero).trans (LinearMap.map_zero _))) (l s u m) }

variable {M} {X Y : M.Parts}

theorem Steady.bot : M.Steady ⊥ := fun _ _ _ _ _ => Submodule.map_bot _

theorem Steady.twisted (x : M.Steady X) (k) : (M.twisted k).Steady fun i => (X i).twisted _ := fun i => (x i).twisted (nsmul_mem (M.nef i) k)

theorem Steady.onto_twist (y : M.Steady Y) (X : M.Parts) (k : ℕ) (i) : IsOnto (((Y i).mod (X i)).twist (k • (M.𝔹 i).h)) (L i).κ (L i).h K :=
  Part.mod_twisted (Y i) (X i) _ ▸ (y.twisted k).isOnto (fun i => (X i).twisted _) i

variable (M) in
include M in
theorem nef_rows (i) {a} : a ∈ window (L i).κ (L i).h K → a ∈ (L i).A.nef := by
  rintro ⟨n, m, rfl | ⟨y, o, rfl⟩⟩
  exacts [nsmul_mem (L i).ample.nef n, nef_trans (one_nsmul (L i).h ▸ nef_sub (L i).ample.nef (mem_Icc.1 m).1 :) (M.tiny i y o)]

variable (M) in
theorem finite_rows (i) {a} (m : a ∈ (L i).A.nef) (U V : Submodule (L i).c.R ((M.V i).obj a)) : 𝔤 U V ≠ ∞ :=
  ne_top_of_le_ne_top ((elen_eq_top_bot _).symm.trans_ne ((M.weak i).finite m)) (QuaternionForms.Gauge.mono _ le_top bot_le)

theorem Steady.casts_round (x : M.Steady X) (k : ℕ) (i) : Casts (((X i).mod ⊥).twist (k • (M.𝔹 i).h)) (((X i).mod ⊥).twist (k • (L i).h)) (L i).κ (L i).h K 0 := by
  have nef {a} (m : a ∈ window (L i).κ (L i).h K) := add_mem (M.nef_rows i m) (nsmul_mem (M.nef i) k)
  have e : k • (M.𝔹 i).h + (k * M.w i) • (M.y i).g = k • (L i).h := by rw [← M.eq i]; module
  refine casts_central ⟨_, _, SetLike.pow_mem_graded (k * M.w i) (M.y i).mem, fun s => (Subring.mem_center_iff.1 ((M.y i).cen ^ (k * M.w i)).2 s).symm⟩ e
    (fun a m => (Part.elen_mod_obj ..).trans_ne (M.finite_rows i (nef m) _ _)) fun a m => ?_
  obtain ⟨bij, onto⟩ := M.bijective_pow i (nef m) (k * M.w i) (b := a + k • (L i).h) (by rw [add_assoc, e])
  rw [Part.act_mod (by rw [add_sub_add_left_eq_sub, ← e, add_sub_cancel_left]; exact SetLike.pow_mem_graded _ (M.y i).mem), ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, ?_⟩
  · rintro ⟨_, v, _, rfl⟩ zero
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 (bij.1 (((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val zero)).trans (map_zero _).symm)))
  rintro ⟨_, v, o, rfl⟩
  obtain ⟨u, p, rfl⟩ := (onto x).ge o
  exact ⟨⟨_, u, p, rfl⟩, rfl⟩

theorem Steady.casts_near {Z : M.Parts} (y : M.Steady Y) (z : M.Steady Z) {k : ℕ} {i} (le : Z i ≤ Y i) (near : ∀ n ∈ Icc 1 K, gap (Y i) (Z i) ((n + k) • (M.𝔹 i).h) ≤ η) :
    Casts (((Z i).mod ⊥).twist (k • (M.𝔹 i).h)) (((Y i).mod ⊥).twist (k • (M.𝔹 i).h)) (L i).κ (L i).h K η :=
  casts_sub le (fun _ m => M.finite_rows i (add_mem (M.nef_rows i m) (nsmul_mem (M.nef i) k)) _ _) fun n m => le_trans (by
    rw [show n • (L i).h + k • (M.𝔹 i).h = (n + k) • (M.𝔹 i).h + (n * M.w i) • (M.y i).g by rw [← M.eq i]; module]
    exact ENNReal.toReal_mono (M.finite_rows i (nsmul_mem (M.nef i) _) _ _) ((z i).gauge_le (y i) (.inl rfl) (M.nef_y i) (nsmul_mem (M.nef i) _) _)) (near n m)

end Weak

variable {D : Scale ι A} {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)]

theorem Scale.deep_twisted {Q : ∀ i, 𝔸.Mod (R i)} (q : Robustness.Ranks.IsDeep (L := fun i => D.stage (R i) i) D.𝒰 Q) (k : ℕ) :
    Robustness.Ranks.IsDeep (L := fun i => D.stage (R i) i) D.𝒰 fun i => (tw 𝔸 _ (k • D.h i)).obj (Q i) := fun ε p => by
  filter_upwards [q _ (div_pos p (Transport.cost_twist_constant_pos r k)), self_mem_nhdsWithin] with θ l (z : 0 < θ)
  refine l.mono fun i ⟨has, le⟩ => ⟨has_twisted (D.ample i) has _, le_trans ?_ ((le_div_iff₀' (Transport.cost_twist_constant_pos r k)).1 le)⟩
  have nef := (D.ample i).nef
  have dom : Dom A ((k : ℝ) • D.h i) (k • D.h i) := by rw [Nat.cast_smul_eq_nsmul]; exact ⟨add_mem (nsmul_mem nef k) (nsmul_mem nef k), (sub_self (k • D.h i)).symm ▸ zero_mem _⟩
  grw [Kind.gauge, Kind.gauge, Transport.thin_tw (A := A) nef dom, Transport.size_tw (A := A) nef dom, mul_add, mul_left_comm]

end FormsAsCovers.Summit.Generic
