import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.ModuleApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.DefectRanks

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift.First

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks Generic ZeroObject
open Language.Thick (coh)
open Transport.Frame (irreg)
open FormsAsCovers.Shear (tw)
open Robustness.Hodge (Idx coef_mem)
open ObjectProperty (homMk)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r N K : ℕ}
  {𝔸 : Axes 𝒜 r} {R L : Type} [Ring R] [Algebra ℚ R] [BigLength R] [Ring L] [BigLength L] {κ : Kind 𝒜} {h a b c : G} {X : 𝔸.Mod R} {T : Halves 𝒜} {ν : 𝔸.Mod R → ℝ} {e : ℝ} {x : B}

section

variable {M V : GrMod 𝒜 (Spaces R)}

def cohTw (X : 𝔸.Mod R) (g) : coh 0 ((tw 𝔸 R g).obj X) ≅ (coh 0 X).twist g := Nonempty.some <| by
  obtain ⟨K, h, ⟨i⟩⟩ := X.obj.exists_saturated
  have rows {K} (h : ∀ a, 𝔸.Saturated (R := R) K a) := GrMod.isoMk (fun a => @asIso _ _ _ _ _ (Rate.Roof.isIso_toRows (h a) 0)) ((Rate.Roof.toRows 𝔸 R 0).app K).comm
  let e := (Rate.Roof.Rows 𝔸 R 0).mapIso ((Axes.Model.twist g).on i) ≪≫ (rows fun a => saturated_twist.2 (h (a + g))).symm ≪≫
    (GrMod.mapCoefficientsFunctor 𝒜 (toQuot R)).mapIso ((K.sc 0).mapHomologyIso (GrMod.twistF 𝒜 _ g)) ≪≫ (GrMod.twistF 𝒜 _ g).mapIso (rows h ≪≫ (Rate.Roof.Rows 𝔸 R 0).mapIso i.symm)
  exact ⟨GrMod.isoMk (fun a => ObjectProperty.isoMk _ ((GrMod.eval 𝒜 _ a).mapIso e)) fun a b x => ObjectProperty.hom_ext _ (e.hom.comm a b x)⟩

def twistZero (M : GrMod 𝒜 (Spaces R)) : M.twist 0 ≅ M := GrMod.isoMk (fun g => eqToIso (congrArg M.obj (add_zero g))) fun a b x => by
  have k {a' b'} (p : a' = a) (q : b' = b) : M.act a' b' x ≫ eqToHom (congrArg M.obj q) = eqToHom (congrArg M.obj p) ≫ M.act a b x := by subst p q; simp
  exact k (add_zero a) (add_zero b)

theorem len_coker (f : M ⟶ V) (c) : len ((cokernel f).obj c) = len (V.obj c) - rank (f.app c) :=
  (len_congr (PreservesCokernel.iso (GrMod.eval 𝒜 _ c) f)).trans (len_cokernel (f.app c))

theorem away_twist (k : Away R κ M) (g) : Away R κ (M.twist g) := fun a y o => show IsIso (M.act (a - y.g + g) (a + g) y.x) from sub_add_eq_add_sub a y.g g ▸ k (a + g) y o

theorem away_part (k : Away R κ M) (g) : Away R κ (T.part M g) := fun a y o =>
  show IsIso (M.act _ _ (T.od y.cen)) from (T.central y.cen).1.symm ▸ away_twist k g a y o

theorem away_iso (k : Away R κ V) (i : M ≅ V) : Away R κ M := fun a => (inverts_congr i.hom inferInstance fun _ _ => inferInstance).2 (k a)

theorem coker_quot (f : M ⟶ V) [Epi f] (a b x) : len (V.obj b) - rank (V.act a b x) ≤ len (M.obj b) - rank (M.act a b x) := by
  rw [← rank_epi_comp (f.app a), ← f.comm]; linarith [rank_sylvester (M.act a b x) (f.app b), rank_of_epi (f.app b)]

theorem away_coker (f : M ⟶ V) (p : Away R κ M) (q : Away R κ V) : Away R κ (cokernel f) := fun a y o => by
  have := p a y o; have := q a y o
  have e := congrArg rank (f.comm (a - y.g) a y.x)
  rw [rank_epi_comp, rank_comp_mono] at e
  refine isoError_eq_zero_iff.1 (le_antisymm ?_ (isoError_nonneg _))
  linarith [isoError_eq ((cokernel f).act (a - y.g) a y.x), coker_quot (cokernel.π f) (a - y.g) a y.x, len_coker f a, len_coker f (a - y.g), rank_of_epi (V.act (a - y.g) a y.x),
    rank_of_mono (V.act (a - y.g) a y.x)]

theorem act_cast {a' b'} (p : a = a') (q : b = b') (x) : M.act a b x ≫ eqToHom (congrArg M.obj q) = eqToHom (congrArg M.obj p) ≫ M.act a' b' x := by subst p q; simp

theorem act_kill {y} (k : κ.Has h X) (o : y ∈ κ.kill) (e : a + y.g = b) : (coh 0 X).act a b y.x = 0 :=
  let ⟨_, p⟩ := exists_twist X e; (p y.cen).symm.trans (by simp [k.kill y o])

theorem coker_rows [NeZero r] {A : Rich 𝔸} {g} (nef : h ∈ A.nef) (d : Dom A (e • h) c) (u : x ∈ κ.U) (m : x ∈ 𝒜 g) (eq : c + g = b) :
    len ((coh 0 X).obj b) - rank ((coh 0 X).act c b x) ≤ cost r e * thin κ.U h g X := by
  have := cost_twist_constant_pos r e
  grw [← loss_le_thin u m, ← loss_tw nef d, loss_eq_sum, ← single_le_sum (fun _ _ => (isSize_lossAt ..).nonneg _) (mem_range.2 r.succ_pos), lossAt_tw,
    ← le_hasSum (hasSum_lossAt ..) 0 fun _ _ => isoError_nonneg _, zero_smul, zero_add, zero_add, add_comm g, eq, isoError_eq]
  linarith [rank_le_src ((coh 0 X).act c b x)]

end

local notation "𝒞" => ObjectProperty.FullSubcategory (Away R κ)

abbrev rowsOf (k : κ.Has h X) : 𝒞 := ⟨coh 0 X, k.inverts⟩

abbrev twist (M : 𝒞) (g : G) : 𝒞 := ⟨_, away_twist M.2 g⟩

variable (T) in
abbrev part (a : G) : 𝒞 ⥤ 𝒞 where
  obj M := ⟨T.part M.obj a, away_part M.2 a⟩
  map f := homMk ⟨fun _ => f.hom.app _, fun _ _ _ => f.hom.comm ..⟩

instance : (part (R := R) (κ := κ) T a).Additive where

variable (T) in
def even (M : 𝒞) (m : x ∈ 𝒜 (b - a)) : (part T a).obj M ⟶ (part T b).obj M := homMk <| GrMod.homMk (fun g => M.obj.act (g + a) (g + b) (T.ev x)) fun g k y o =>
  (Generic.act_comp M.obj (T.auxMap_mem (by rwa [add_sub_add_right_eq_sub])) ..).symm.trans
    ((congrArg _ (T.comm y x).eq.symm).trans (Generic.act_comp M.obj (T.ev_mem (by rwa [add_sub_add_left_eq_sub])) ..))

theorem hom_ext {M V : 𝒞} {f g : M ⟶ V} (e : ∀ a, f.hom.app a = g.hom.app a) : f = g := ObjectProperty.hom_ext _ (GrMod.hom_ext e)

variable (F : Lifter T κ h N ν L) {M V : (Away R κ).FullSubcategory}

def module (M : 𝒞) : GrMod 𝒜 (Spaces L) := .mk' (fun a => F.Λ.obj ((part T a).obj M)) (fun _ _ _ m => F.Λ.map (even T M m))
  (fun _ _ _ _ _ _ => (congrArg _ (hom_ext fun _ => by simp [even]; rfl)).trans F.Λ.map_add) (fun _ _ => (congrArg _ (hom_ext fun _ => by simp [even])).trans (F.Λ.map_id _))
  fun _ _ _ _ _ m _ _ => (congrArg _ (hom_ext fun _ => (congrArg (M.obj.act _ _) (T.ev.map_mul ..)).trans
    (Generic.act_comp M.obj (T.ev_mem (by rwa [add_sub_add_left_eq_sub])) ..))).trans (F.Λ.map_comp (even T M _) (even T M _))

theorem module_act (m : x ∈ 𝒜 (b - a)) : (module F M).act a b x = F.Λ.map (even T M m) := by unfold module; rw [GrMod.mk'_act m]

abbrev lift : 𝒞 ⥤ GrMod 𝒜 (Spaces L) where
  obj := module F
  map f := GrMod.homMk (fun a => (part T a ⋙ F.Λ).map f) fun _ _ _ m => by
    rw [module_act F m, module_act F m]; simp only [Functor.comp_map, ← F.Λ.map_comp]; refine congrArg F.Λ.map (hom_ext fun g => ?_); exact f.hom.comm (g + _) (g + _) (T.ev _)
  map_id _ := GrMod.hom_ext fun a => (part T a ⋙ F.Λ).map_id _
  map_comp _ _ := GrMod.hom_ext fun a => (part T a ⋙ F.Λ).map_comp ..

instance : (lift F).Additive := ⟨GrMod.hom_ext fun a => (part T a ⋙ F.Λ).map_add⟩

def partTwist (M : 𝒞) (e : a + b = c) : (part T a).obj (twist M b) ≅ (part T c).obj M :=
  have k (g) : g + a + b = g + c := e ▸ add_assoc ..
  ObjectProperty.isoMk _ (GrMod.isoMk (fun g => eqToIso (congrArg M.obj.obj (k g))) fun _ _ _ => act_cast (k _) (k _) _)

def liftTwist (M : 𝒞) (g) : module F (twist M g) ≅ (module F M).twist g := GrMod.isoMk (fun _ => F.Λ.mapIso (partTwist M rfl)) <| GrMod.Hom.comm <|
  GrMod.homMk (E := module F (twist M g)) (F := (module F M).twist g) (fun _ => F.Λ.map (partTwist M rfl).hom) fun a b x m => by
    change (module F _).act a b x ≫ _ = _ ≫ (module F M).act (a + g) (b + g) x
    rw [module_act F m, module_act F (by rwa [add_sub_add_right_eq_sub]), ← F.Λ.map_comp, ← F.Λ.map_comp]
    exact congrArg _ (hom_ext fun _ => act_cast (add_assoc ..) (add_assoc ..) _)

theorem coker_lift (f : M ⟶ V) (l : ∀ n ∈ Icc 1 N, len (V.obj.obj (n • h)) - rank (f.hom.app (n • h)) ≤ e) : len (F.Λ.obj V) ≤ rank (F.Λ.map f) + N * e := by
  have := (F.le ⟨_, away_coker f.hom M.2 V.2⟩).trans (sum_le_card_nsmul _ _ e fun n m => (len_coker ..).trans_le (l n m))
  rw [F.rank_eq f (away_coker f.hom M.2 V.2)]; simp at this; linarith

theorem away_lift (M : 𝒞) : Away L κ (module F M) := fun a z o => by
  have m : z.x ∈ 𝒜 (a - (a - z.g)) := by rw [sub_sub_cancel]; exact z.mem
  have (g : G) : IsIso ((even T M m).hom.app g) := show IsIso (M.obj.act (g + (a - z.g)) (g + a) (T.ev z.cen)) by rw [(T.central z.cen).2, ← add_sub_assoc]; exact M.2 _ z o
  rw [module_act F m]; exact (F.Λ.mapIso (ObjectProperty.isoMk _ (GrMod.isoMk (fun g => asIso ((even T M m).hom.app g)) (even T M m).hom.comm))).isIso_hom

theorem kill_lift {y : Form 𝒜} (z : ∀ a b, a + y.g = b → M.obj.act a b y.x = 0) (a) : (module F M).act a (a + y.g) y.x = 0 := by
  rw [module_act F (by rw [add_sub_cancel_left]; exact y.mem), ← F.Λ.map_zero]
  exact congrArg _ (hom_ext fun _ => (congrArg (M.obj.act _ _) (T.central y.cen).2).trans (z _ _ (add_assoc ..)))

theorem has_tw [NeZero r] {A : Rich 𝔸} (am : IsAmple A h) (k : κ.Has h X) (g) : κ.Has h ((tw 𝔸 R g).obj X) :=
  have l := loose_tw am k.loose g; ⟨l.1, fun y o => kills_iff.1 (Tests.Mods.kills_twist_obj.2 (kills_iff.2 (k.kill y o))), l.3⟩

theorem len_lift [NeZero r] {A : Rich 𝔸} (am : IsAmple A h) (k : κ.Has h X) (l : ∀ n ∈ Icc 1 N, irreg X (n • h + a) ≤ e) :
    |len ((module F (rowsOf k)).obj a) - ν ((tw 𝔸 R a).obj X)| ≤ N * e := F.rows _ (cohTw X a).inv k.inverts (has_tw am k a) fun n m =>
  ⟨(isoError_eq_zero_iff.2 inferInstance).trans_le ((Frame.irreg_nonneg ..).trans (l n m)), le_trans (by simp [irreg_eq, side]) (l n m)⟩

variable (𝔸 κ h) in
def IsRows (K : ℕ) (M : GrMod 𝒜 (Spaces R)) (e : ℝ) : Prop := ∃ X : 𝔸.Mod R, κ.Has h X ∧ Nonempty (M ≅ coh 0 X) ∧ ∀ n ∈ Icc 1 K, irreg X (n • h) ≤ e

theorem isNear_rows {M} (k : κ.Has h X) (i : M ≅ coh 0 X) (pos : 0 ≤ e) (l : ∀ n ∈ Icc 1 K, irreg X (n • h) ≤ e) : IsNear κ h K M X e :=
  ⟨k, ⟨_, 𝟙 _, i.hom, fun _ _ => ⟨⟨away_iso k.inverts i _, away_iso k.inverts i _, k.inverts _⟩, (isoError_eq_zero_iff.2 inferInstance).trans_le pos,
    (isoError_eq_zero_iff.2 inferInstance).trans_le pos⟩⟩, l⟩

def homology {U V W : Spaces L} (f : U ⟶ V) (g : V ⟶ W) : ℝ := len V - rank f - rank g

theorem desc_eq {U V W : GrMod 𝒜 (Spaces R)} (f : U ⟶ V) (g : V ⟶ W) (z c) : rank ((cokernel.desc f g z).app c) = rank (g.app c) := by
  rw [← rank_epi_comp ((cokernel.π f).app c), ← GrMod.comp_app, cokernel.π_desc]

theorem rank_lift (f : M ⟶ V) (a) : rank ((part T a ⋙ F.Λ).map f) = len ((part T a ⋙ F.Λ).obj V) - len ((part T a ⋙ F.Λ).obj ⟨_, away_coker f.hom M.2 V.2⟩) := by
  let u := (part T a).map f
  let p := (part T a).map (homMk (cokernel.π f.hom) : V ⟶ ⟨_, away_coker f.hom M.2 V.2⟩)
  let d := cokernel.desc u.hom p.hom (GrMod.hom_ext fun _ => GrMod.congr_app (cokernel.condition f.hom) _)
  have (c : G) : IsIso (d.app c) := isoError_eq_zero_iff.1 (by
    rw [isoError_eq, desc_eq, len_coker]; change len (V.obj.obj (c + a)) - rank (f.hom.app _) + len ((cokernel f.hom).obj _) - 2 * rank ((cokernel.π f.hom).app _) = 0
    rw [rank_of_epi ((cokernel.π f.hom).app _), len_coker]; ring)
  exact (F.rank_eq u (away_coker _ (away_part M.2 _) (away_part V.2 _))).trans
    (congrArg _ (len_congr (F.Λ.mapIso (ObjectProperty.isoMk _ (GrMod.isoMk (fun c => asIso (d.app c)) d.comm)))))

theorem defect_cokernel_le {U V W : GrMod 𝒜 (Spaces R)} (f : U ⟶ V) (g : V ⟶ W) (z : f ≫ g = 0) {n : ℕ} (l : ∀ k < r + 2, homology (f.app ((n + k) • 𝔸.h)) (g.app _) ≤ e) :
    koszulHomologyLength₃ 𝔸 (cokernel g) (n • 𝔸.h) ≤ koszulHomologyLength₃ 𝔸 W (n • 𝔸.h) + koszulHomologyLength₃ 𝔸 (cokernel f) (n • 𝔸.h) + 2 ^ (r + 1) * ((r + 2) * e) := by
  have z' : f ≫ Abelian.factorThruImage g = 0 := zero_of_comp_mono (Abelian.image.ι g) (by simpa)
  have near := abs_le.1 <| abs_defect_sub_le_of_isoError (cokernel.desc f _ z') fun k o => le_trans (by
    generalize (n + k) • 𝔸.h = c
    have e := congrArg rank (GrMod.congr_app (Abelian.image.fac g) c)
    rw [GrMod.comp_app, rank_comp_mono] at e
    rw [isoError_eq, desc_eq, len_coker, homology, ← rank_of_epi ((Abelian.factorThruImage g).app c), e]; linarith) (l k o)
  linarith [near.1, show koszulHomologyLength₃ 𝔸 (cokernel g) _ ≤ koszulHomologyLength₃ 𝔸 W _ + koszulHomologyLength₃ 𝔸 (Abelian.image g) _ from (koszulHomologyLength_shortExact_le (𝔸 := 𝔸) (c := n • 𝔸.h) (shortExact_kernel (cokernel.π g))).2.1]

structure Suits (l : Stage r) (K : ℕ) (ν : l.Cx → ℝ) : Prop where
  small : l.κ.Small l.A ((K : ℝ)⁻¹ • l.h)
  unit : ∀ y ∈ l.κ.unit, l.h - y.g ∈ l.A.nef
  firm (ω : ℝ → ℝ) : IsFirm l.κ l.h ν ω 0

theorem Suits.mono {l : Stage r} {ν} (s : Suits l K ν) (pos : 0 < N) (le : N ≤ K) : Suits l N ν := ⟨s.1.mono l.ample.nef (inv_anti₀ (mod_cast pos) (mod_cast le)), s.2, s.3⟩

variable (r) in
theorem exists_full [NeZero r] : ∃ K > (0 : ℕ), ∃ D ≥ (0 : ℝ), ∀ (l : Stage r), l.κ.Small l.A ((K : ℝ)⁻¹ • l.h) → ∀ {M V W : l.Mod} {X Y Z : l.Cx} {t η},
    Short l.h K M V W η → IsNear l.κ l.h K M X η → IsNear l.κ l.h K V Y η → IsNear l.κ l.h K W Z η → (∀ ω, IsFirm l.κ l.h t ω 0) → |t Y - t X - t Z| ≤ D * η := by
  obtain ⟨K, -, C, one, D, pos, k⟩ := exists_short r
  obtain ⟨N, a, b⟩ := ((eventually_gt_atTop K).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop C)).exists
  refine ⟨N, by omega, D, pos, fun l small M V W X Y Z t η ⟨f, g, z, s⟩ x y w firm => ?_⟩
  simpa using k l (small.mono l.ample.nef (inv_anti₀ (by positivity) b)) (ω := fun θ => l.κ.gauge l.h θ X ⊔ l.κ.gauge l.h θ Y ⊔ l.κ.gauge l.h θ Z)
    ⟨f, g, z, fun n m => s n (Icc_subset_Icc_right a.le m)⟩ (x.mono le_rfl) (y.mono le_rfl) (w.mono le_rfl) (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp) (firm _)

variable (r N) in
theorem exists_exact [NeZero r] : ∃ K > (0 : ℕ), ∃ C ≥ (0 : ℝ), ∀ {l : Stage r} (𝔹) [Same l.𝔸 𝔹], 𝔹.h = l.h → ∀ {L : Type} [Ring L] [BigLength L] {T} {ν : l.Cx → ℝ} (F : Lifter T l.κ l.h N ν L),
    Suits l K ν → ∀ {U V W : (Away l.c.R l.κ).FullSubcategory} (f : U ⟶ V) (g : V ⟶ W) {e}, f.hom ≫ g.hom = 0 → IsRows l.𝔸 l.κ l.h K V.obj e → IsRows l.𝔸 l.κ l.h K W.obj e →
      (∀ n ∈ Icc 1 K, homology (f.hom.app (n • l.h)) (g.hom.app _) ≤ e ∧ koszulHomologyLength₃ 𝔹 (cokernel f.hom) (n • l.h) ≤ e ∧ koszulHomologyLength₃ 𝔹 (cokernel g.hom) (n • l.h) ≤ e) →
        homology ((part T 0 ⋙ F.Λ).map f) ((part T 0 ⋙ F.Λ).map g) ≤ C * e := by
  obtain ⟨K₁, p₁, D, D0, short⟩ := exists_full r
  obtain ⟨K, round, big⟩ := ((eventually_round r (K₁ + N)).and (eventually_gt_atTop (K₁ + N))).exists
  refine ⟨K, by omega, (3 * N + D) * K, by positivity, fun {l} 𝔹 _ eq L _ _ T ν F s U V W f g e z v w k => ?_⟩
  have nef := l.ample.nef; have := cost_twist_constant_pos r K
  have pos := koszulHomologyLength_nonneg₂.trans (k 1 (mem_Icc.2 (by omega))).2.1
  have le : e ≤ K * e := le_mul_of_one_le_left pos (mod_cast by omega)
  have dom {c} (o : c ∈ l.window K) : Dom l.A ((K : ℝ) • l.h) c := Nat.cast_smul_eq_nsmul ℝ K l.h ▸ ⟨add_mem (nsmul_mem nef _) (by simpa using add_mem o.1 nef), o.2⟩
  have quot {U V : (Away l.c.R l.κ).FullSubcategory} (f : U ⟶ V) (v : IsRows l.𝔸 l.κ l.h K V.obj e) (k : ∀ n ∈ Icc 1 K, koszulHomologyLength₃ 𝔹 (cokernel f.hom) (n • l.h) ≤ e) :
      ∃ Q : l.Cx, IsNear l.κ l.h (K₁ + N) (cokernel f.hom) Q (K * e) ∧ len ((part T 0 ⋙ F.Λ).obj V) - rank ((part T 0 ⋙ F.Λ).map f) ≤ ν Q + N * (K * e) := by
    obtain ⟨X, has, ⟨i⟩, -⟩ := v
    have away := away_coker f.hom U.2 V.2
    let π := i.inv ≫ cokernel.π f.hom
    have : Epi π := epi_comp ..
    obtain ⟨Q, near, -⟩ := round l 𝔹 eq s.1 s.2 (ω := fun θ => cost r K * thin l.κ.U l.h (θ • l.h) X) away
      (fun y o a => zero_of_epi_comp (π.app a) (by rw [← π.comm, act_kill has o rfl, zero_comp])) k
      (fun c o => (rank_of_epi (π.app c)).ge.trans ((rank_le_src _).trans ((len_le_row ..).trans (row_le nef (dom o) X)))) (by simpa using has.thick.const_mul _)
      fun θ => ⟨mul_nonneg (by positivity) (thin_nonneg ..), fun x u m c o _ => sub_le_iff_le_add'.1 ((coker_quot π ..).trans (coker_rows nef (dom o) u m rfl))⟩
    exact ⟨Q, near, by rw [rank_lift, sub_sub_cancel]; exact F.near _ away (IsNear.mono ⟨near.1, (near.2.symm.iso (twistZero _).symm).symm, near.3⟩ le_rfl)⟩
  obtain ⟨⟨Q₁, n₁, l₁⟩, Q₂, n₂, l₂⟩ := And.intro (quot f v fun n m => (k n m).2.1) (quot g w fun n m => (k n m).2.2)
  obtain ⟨X, has, ⟨i⟩, reg⟩ := w
  have near := (isNear_rows has i pos reg).mono le (N := K₁ + N)
  have l₃ := F.rows (a := 0) (e := K * e) (away_part W.2 _) (twistZero _ ≪≫ i).hom W.2 has fun n m =>
      ⟨(isoError_eq_zero_iff.2 inferInstance).trans_le (by positivity), near.irreg n (Icc_subset_Icc_right (by omega) m)⟩
  have t : Short l.h K₁ (cokernel f.hom) W.obj (cokernel g.hom) (K * e) := ⟨cokernel.desc _ _ z, cokernel.π _, zero_of_epi_comp (cokernel.π _) (by simp), fun n m => by
    have a := (k n (Icc_subset_Icc_right (by omega) m)).1
    have b : rank (f.hom.app (n • l.h) ≫ g.hom.app _) = 0 := rank_eq_zero_iff.2 (GrMod.congr_app z _)
    simp only [desc_eq, rank_of_epi ((cokernel.π g.hom).app _), len_coker]
    unfold homology at a
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [a, b, pos, le, rank_sylvester (f.hom.app (n • l.h)) (g.hom.app _)]⟩
  have l₄ := short l (s.mono p₁ (by omega)).1 t (n₁.mono le_rfl) (near.mono le_rfl) (n₂.mono le_rfl) s.firm
  rw [homology]; linarith only [l₁, l₂, show _ ≤ len ((part T 0 ⋙ F.Λ).obj W) - _ from (abs_le.1 l₃).1, (abs_le.1 l₄).1]

end FormsAsCovers.Summit.Prime.Lift.First
