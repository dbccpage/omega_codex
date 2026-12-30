import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Defect.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.WeakModuleSubquotients

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Strong.Defect

open Products (GradedSubmodules power Shifted)
open Products.Rough hiding Valuation Valued exists_carry exists_tiny
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Filter
open Products.Spans (Slide)
open RamanujanBound.Axes Transport
open Transport.Frame (rowsOf irreg gauge_eq)
open Generic (Part koszul)
open Robustness.Hodge (delta)

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

section
variable {G B S K V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r c n : ℕ} {𝔸 : Axes 𝒜 r}
  {M W : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {L ε δ : ℝ} {a : G} [Module ℝ G]

variable (n 𝔸 L ε) in
structure IsDefect (Δ : Bool → Part W → Part W → ℝ) : Prop where
  add (s : Bool) {X Y Z : Part W} : X ≤ Y → Y ≤ Z → Δ s Z X ≤ Δ s Y X + Δ s Z Y
  zero (s : Bool) (X : Part W) : Δ s X X = 0
  near (s : Bool) {X Y X' Y' : Part W} {η : ℝ} : X ≤ Y → X' ≤ Y' → X ≤ X' → Y ≤ Y' →
    (∀ t ∈ Icc 1 n, letI gap (Y X : Part W) := (𝔤 (Y.row (t • 𝔸.h)) (X.row _)).toReal; gap Y X + gap Y' X' - 2 * gap Y X' ≤ η) → |Δ s Y X - Δ s Y' X'| ≤ η
  close {X Y : Part W} {η m : ℝ} : X ≤ Y → 0 < η → (∀ t ∈ Icc 1 n, koszul 𝔸 (Y.mod X) (t • 𝔸.h) ≤ .ofReal η ∧ ε * (𝔤 (Y.row (t • 𝔸.h)) (X.row _)).toReal ≤ m) →
    (∀ t ∈ Icc 1 n, koszul 𝔸 (Y.mod ⊥) (t • 𝔸.h) ≤ .ofReal η ∧ koszul 𝔸 (X.mod ⊥) (t • 𝔸.h) ≤ .ofReal η) →
    |Δ true Y X + Δ false Y X| ≤ η + m ∧ ∀ s, Δ s Y X ≤ L * η + m

def home (h : G) (J k : ℕ) (Y : Part W) : Part (twists W (slots h J k)) :=
  Generic.Part.map (V := W.twist (slots h J k (0, true, 0))) ⟨fun a => Y.row (a + _), fun _ _ _ m => Y.keeps (by simpa using m)⟩ (single W _ _)

theorem IsDefect.swap {Δ} (h : IsDefect (W := W) n 𝔸 L ε Δ) : IsDefect n 𝔸 L ε (Δ !·) :=
  ⟨fun _ => h.add _, fun _ => h.zero _, fun _ => h.near _, fun l p k e => (h.close l p k e).imp (add_comm (Δ true ..) _ ▸ ·) fun h _ => h _⟩

def IsNull (f : W ⟶ M) (a : G) : Prop := Rk (f.app a).hom.ker ⊥ = 0 ∧ Rk ⊤ (f.app a).hom.range = 0

theorem null_pi {ι : Type} [Fintype ι] {f : W ⟶ M} {a : ι → G} (h : ∀ i, IsNull f (a i)) : letI g := LinearMap.piMap fun i => (f.app (a i)).hom; Rk g.ker ⊥ = 0 ∧ Rk ⊤ g.range = 0 := by
  have x := (Rk.pi ..).trans (sum_eq_zero fun i _ => (h i).1); have y := (Rk.pi ..).trans (sum_eq_zero fun i _ => (h i).2)
  constructor <;> [convert x; convert y] <;> ext <;> simp [funext_iff, Classical.skolem]

theorem koszul_eq (f : W ⟶ M) (h : ∀ j : ℤ, -1 ≤ j → IsNull f (a + j • 𝔸.h)) : koszul 𝔸 W a = koszul 𝔸 M a := sum_congr rfl fun p _ => by
  have x : IsNull f (a + p • 𝔸.h - 𝔸.h) := by convert h (p - 1) (by omega) using 1; module
  have y : IsNull f (a + p • 𝔸.h) := by simpa using h p (by omega)
  have z : IsNull f (a + p • 𝔸.h + 𝔸.h) := by convert h (p + 1) (by omega) using 1; module
  generalize a + p • 𝔸.h = b at x y z
  refine le_antisymm ?_ (by simpa using (Generic.Shadow.of (W := .univ) f).homol_le (𝔸 := 𝔸) (b := b) p trivial trivial trivial ((gauge_eq ..).trans z.1).le ((gauge_eq ..).trans y.2).le)
  have comm p q a b v : delta 𝔸 M p q a b (f.app a <| v ·) = (f.app b <| delta 𝔸 W p q a b v ·) := funext fun _ => by simp only [Robustness.Hodge.delta_apply, map_sum, hom_act]
  rw [Robustness.Hodge.homol, Robustness.Hodge.homol, gauge_eq, gauge_eq]
  let g := LinearMap.piMap fun _ : Robustness.Hodge.Idx r p => (f.app b).hom; let U := Robustness.Hodge.bounds 𝔸 W p b
  refine (Rk.triangle _ (U ⊔ g.ker) _).trans ((add_le_of_nonpos_right ((Rk.self_sup ..).trans_le ((Rk.anti_right bot_le).trans (null_pi fun _ => y).1.le))).trans ?_)
  rw [← Rk.map_map]
  refine (Rk.triangle _ (Robustness.Hodge.bounds 𝔸 M p b) _).trans ((add_le_of_nonpos_right ((Rk.range_left ..).trans_le ((Rk.anti_right ?_).trans (null_pi fun _ => x).2.le))).trans (Rk.mono_left ?_))
  · rintro _ ⟨v, rfl⟩; exact ⟨_, ⟨v, rfl⟩, (comm ..).symm⟩
  · rintro _ ⟨v, m, rfl⟩; exact (comm _ _ _ _ v).trans (by rw [show delta 𝔸 W p (p + 1) b (b + 𝔸.h) v = 0 from m]; exact funext fun _ => map_zero _)

def back (f : W ⟶ M) (Z : GradedSubmodules M) : Part W := ⟨(pre f Z).1, fun _ _ _ _ => (pre f Z).2 ..⟩
def forth (f : W ⟶ M) (Y : Part W) : GradedSubmodules M := GradedSubmodules.map (Y.ι ≫ f) ⊤

theorem forth_apply (f : W ⟶ M) (Y a) : (forth f Y).1 a = (Y.row a).map (f.app a).hom := (Submodule.map_comp ..).trans (congrArg _ (Submodule.map_subtype_top _))

theorem forth_mono (f : W ⟶ M) : Monotone (forth f) := fun _ _ l a => by rw [forth_apply, forth_apply]; exact Submodule.map_mono (l a)

theorem le_back (f : W ⟶ M) (Y) : Y ≤ back f (forth f Y) := fun _ v m => ⟨⟨v, m⟩, trivial, rfl⟩

variable {f : W ⟶ M}

theorem IsNull.onto (h : IsNull f a) (U) : Rk U ((U.comap (f.app a).hom).map (f.app a).hom) = 0 := by
  rw [Submodule.map_comap_eq, Rk.inf_self]; exact le_zero_iff.1 ((Rk.mono_left le_top).trans h.2.le)

theorem IsNull.back (h : IsNull f a) (Y X) : (𝔤 ((back f Y).row a) ((back f X).row a)).toReal = ex (Y.1 a) (X.1 a) := by
  rw [gauge_eq]; exact congrArg _ ((Rk.comap_le ..).antisymm ((Rk.triangle ..).trans ((add_le_of_nonpos_left (h.onto _).le).trans (Rk.map_left ..).le)))

theorem IsNull.forth (h : IsNull f a) (Y X : Part W) : (𝔤 (Y.row a) (X.row a)).toReal = ex ((forth f Y).1 a) ((forth f X).1 a) := by
  rw [gauge_eq, forth_apply, forth_apply]
  exact congrArg _ ((Rk.map_map ..).trans ((Rk.anti_right le_sup_left).antisymm ((Rk.triangle ..).trans
    (add_le_of_nonpos_right ((Rk.self_sup ..).trans_le ((Rk.anti_right bot_le).trans h.1.le)))))).symm

variable [HasLengths M]

theorem koszul_back {X Y : GradedSubmodules M} (l : X ≤ Y) (h : ∀ j : ℤ, -1 ≤ j → IsNull f (a + j • 𝔸.h)) :
    koszul 𝔸 ((back f Y).mod (back f X)) a ≤ .ofReal (submoduleKoszulLength 𝔸.cen 𝔸.h Y a + submoduleKoszulLength 𝔸.cen 𝔸.h X a) := by
  have : HasLengths (GradedSubmodules.quot X) := fun a => inferInstanceAs (Finite' K (_ ⧸ X.1 a))
  let g : (back f Y).mod (back f X) ⟶ GradedSubmodules.step X Y := GrMod.homMk (fun a => ModuleCat.ofHom ((Submodule.mapQ _ (X.1 a) (f.app a).hom le_rfl).restrict fun _ ⟨v, i, e⟩ => ⟨_, i, e ▸ rfl⟩))
    fun _ _ s m => by rw [Generic.Part.act_mod m]; exact Generic.Part.hom_ext fun v _ => Subtype.ext (congrArg Submodule.Quotient.mk (hom_act f s v))
  have null {a} (h : IsNull f a) : IsNull g a := by
    refine ⟨Rk.eq_zero ?_, le_zero_iff.1 (((Rk.comap_le (Submodule.subtype _) ..).trans ((Rk.map_le (X.1 a).mkQ ..).trans (h.onto (Y.1 a)).le)).trans' (Rk.mono (fun v _ => v.2) ?_))⟩
    · rintro ⟨_, v, _, rfl⟩ z; exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ((Submodule.Quotient.mk_eq_zero (X.1 a)).1 (congrArg Subtype.val z)))
    · rintro w ⟨_, ⟨v, m, rfl⟩, e⟩; exact ⟨⟨_, v, m, rfl⟩, Subtype.ext e⟩
  refine ((koszul_eq g fun j l => null (h j l)).trans (submoduleKoszulLength_top_eq_sum_homology ..).symm).trans_le (ENNReal.ofReal_le_ofReal ?_)
  grw [submoduleKoszulLength_top_mod (z := 𝔸.cen) 𝔸.mem, (submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem (GradedSubmodules.proj X) Y a).2.2, show pre (GradedSubmodules.proj X) ⊥ = X from GradedSubmodules.ext fun a => (X.1 a).ker_mkQ, inf_eq_right.2 l]

theorem koszul_forth (Y : Part W) (h : ∀ j : ℤ, -1 ≤ j → IsNull f (a + j • 𝔸.h)) : koszul 𝔸 (Y.mod ⊥) a = .ofReal (submoduleKoszulLength 𝔸.cen 𝔸.h (forth f Y) a) := by
  obtain ⟨g, e, -⟩ := exists_into (Y.incl ≫ f) (forth f Y) (by rintro a ⟨_, v, m, rfl⟩; exact le_back f Y a m)
  rw [← submoduleKoszulLength_top_mod (z := 𝔸.cen) 𝔸.mem, submoduleKoszulLength_top_eq_sum_homology]
  refine koszul_eq g fun j l => ⟨le_zero_iff.1 (((Rk.comap_le (Y.incl.app _).hom ..).trans (h j l).1.le).trans' (Rk.mono (fun v z => (e ..).symm.trans (congrArg Subtype.val z)) ?_)), Rk.eq_zero ?_⟩
  · rintro ⟨_, v, _, rfl⟩ (rfl : v = 0); rfl
  · rintro ⟨_, v, -, rfl⟩ -; exact ⟨⟨_, v.1, v.2, rfl⟩, Subtype.ext (e ..)⟩

theorem koszul_end (Y : GradedSubmodules M) (h : ∀ j : ℤ, -1 ≤ j → IsNull f (a + j • 𝔸.h)) : koszul 𝔸 ((back f Y).mod ⊥) a ≤ .ofReal (submoduleKoszulLength 𝔸.cen 𝔸.h Y a) := by
  refine (koszul_forth _ h).trans_le (ENNReal.ofReal_le_ofReal (sub_eq_zero.1 (abs_nonpos_iff.1 ?_)).ge)
  refine (abs_submoduleKoszulLength_sub_le_sum (z := 𝔸.cen) (fun a => (forth_apply ..).trans_le (Submodule.map_comap_le ..)) a).trans (sum_nonpos fun T _ => ?_)
  rw [forth_apply]; exact (congrArg ENNReal.toReal (IsNull.onto (by simpa using h #T (by omega)) _)).le

theorem IsDefect.subadditivePair_of_isDefect {Δ} (h : IsDefect (W := W) n 𝔸 L ε Δ) (one : 1 ≤ n) (null : ∀ t ≥ (1 : ℕ), ∀ j : ℤ, -1 ≤ j → IsNull f (t • 𝔸.h + j • 𝔸.h)) :
    IsSubadditivePair n 𝔸 L ε (fun s Y X => Δ s (back f Y) (back f X)) ∧ ∀ {X Y}, X ≤ Y → Δ true Y X = Δ true (back f (forth f Y)) (back f (forth f X)) := by
  have mono {X Y} (l : X ≤ Y) : back f X ≤ back f Y := fun a => Submodule.comap_mono (l a)
  have row t (m : t ∈ Icc 1 n) : IsNull f (t • 𝔸.h) := by simpa using null t (mem_Icc.1 m).1 0
  refine ⟨⟨fun s _ _ _ p q => h.add s (mono p) (mono q), fun _ _ => h.zero .., fun s _ _ _ _ _ a b c d k => h.near s (mono a) (mono b) (mono c) (mono d) fun t m => by
    simpa only [(row t m).back] using k t m, fun {X Y η m} l k => ?_⟩, fun {X Y} l => sub_eq_zero.1 (abs_nonpos_iff.1 (h.near _ l (mono (forth_mono f l)) (le_back f X) (le_back f Y) fun t m => ?_))⟩
  · have pos := (submoduleKoszulLength_nonneg (z := 𝔸.cen) 𝔸.mem ..).trans (k 1 (mem_Icc.2 ⟨le_rfl, one⟩)).1.1
    have each : ∀ᶠ x in nhdsWithin (2 * η) (Set.Ioi (2 * η)), _ := eventually_nhdsWithin_of_forall fun x (lt : _ < x) => h.close (η := x) (m := m) (mono l)
      (by linarith only [lt, pos]) (fun t m =>
        ⟨(koszul_back l (null t (mem_Icc.1 m).1)).trans (ENNReal.ofReal_le_ofReal (by linarith only [lt, (k t m).1.1, (k t m).1.2])), (row t m).back .. ▸ (k t m).2⟩)
      fun t m => by constructor <;> exact (koszul_end _ (null t (mem_Icc.1 m).1)).trans (ENNReal.ofReal_le_ofReal (by linarith only [lt, pos, (k t m).1.1, (k t m).1.2]))
    have id := tendsto_id.mono_left (nhdsWithin_le_nhds (a := 2 * η) (s := .Ioi (2 * η)))
    exact ⟨ge_of_tendsto (id.add_const m) (each.mono fun _ => And.left), fun s => ge_of_tendsto ((id.const_mul L).add_const m) (each.mono fun _ h => h.2 s)⟩
  beta_reduce; rw [(row t m).forth Y X, (row t m).back, gauge_eq, forth_apply f Y, ex_map]; exact (sub_eq_zero.2 (two_mul _).symm).le
end

theorem exists_defect (r n : ℕ) [NeZero r] (one : 1 ≤ n) : ∃ (N J : ℕ) (C : ℝ),
    ∀ {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] [Algebra ℚ Kᵐᵒᵖ]
    {𝔹 : Axes 𝒜 r} {A : Language.Rich 𝔹} (𝔸) [Same 𝔹 𝔸] {F : 𝔹.Mod Kᵐᵒᵖ} {V} (f : V ⟶ rowsOf F) {X Y : Part V} {δ ε} (L), Rate.Moves 𝒜 .univ → IsAmple A 𝔸.h →
    (∀ c ∈ A.nef, irreg F c = 0 ∧ IsNull f c) → X ≤ Y → 0 < δ → ε ∈ Set.Icc 0 1 → (∀ t ∈ Icc 1 N, letI a := t • 𝔸.h
      (koszul 𝔸 (Y.mod ⊥) a ≤ .ofReal δ ∧ koszul 𝔸 (X.mod ⊥) a ≤ .ofReal δ) ∧ ε * (𝔤 (Y.row a) (X.row a)).toReal ≤ δ) →
    ∀ᶠ k in atTop, ∀ Δ, IsDefect n 𝔸 L ε Δ → ∀ s, |Δ s (home 𝔸.h J k Y) (home 𝔸.h J k X)| ≤ C * δ := by
  obtain ⟨N, J, C, main⟩ := exists_eventually_isSubadditivePair r n
  refine ⟨N, J, C, ?_⟩
  intro G B S K _ _ _ _ _ _ 𝒜 _ _ _ 𝔹 A 𝔸 _ F V f X Y δ ε L moves am reg le δ0 mem small
  have nef (t) (_ : t ≥ (1 : ℕ)) (j : ℤ) (_ : -1 ≤ j) : t • 𝔸.h + j • 𝔸.h ∈ A.nef := by convert A.nef.smul_mem (show (0 : ℝ) ≤ t + j by norm_cast; omega) am.nef using 1; module
  refine (main 𝔸 L moves am (reg · · |>.1) (forth_mono f le) δ0 mem ?_).mono fun k main => ?_
  · rintro _ ⟨t, m, rfl⟩
    simpa only [koszul_forth _ fun j l => (reg _ (nef t (mem_Icc.1 m).1 j l)).2, ENNReal.ofReal_le_ofReal_iff δ0.le, (reg _ (nsmul_mem am.nef t)).2.forth] using small t m
  suffices ∀ Δ, IsDefect n 𝔸 L ε Δ → |Δ true (home 𝔸.h J k Y) (home 𝔸.h J k X)| ≤ C * δ from fun _ h => Bool.forall_bool.2 ⟨this _ h.swap, this _ h⟩
  intro Δ h
  let g : twists V (slots 𝔸.h J k) ⟶ twists (rowsOf F) (slots 𝔸.h J k) :=
    ⟨fun _ => ModuleCat.ofHom (.piMap fun _ => (f.app _).hom), fun _ _ x => ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => hom_act f x (v i))⟩
  obtain ⟨scores, eq⟩ := h.subadditivePair_of_isDefect (f := g) one fun t a j b => null_pi fun _ => (reg _ (add_mem (nef t a j b) (nsmul_mem am.nef _))).2
  have same (Y : Part V) : forth g (home 𝔸.h J k Y) = GradedSubmodules.map (enter _ Unit k 0 true) (twist (GradedSubmodules.pow Unit (forth f Y)) _) := GradedSubmodules.ext fun a => by
    have e v : g.app a ((single V _ (0, true, 0)).app a v) = (enter _ Unit k 0 true).app a fun _ => f.app _ v :=
      (Pi.single_op (fun _ => f.app _) (fun _ => map_zero _) ..).symm.trans (by
        rw [enter_app, Fintype.sum_unique, show finIndex k (default : Unit) = 0 from congrArg (Fin.ofNat _) (Nat.lt_one_iff.1 (Fintype.equivFin Unit default).2)])
    rw [forth_apply]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨_, fun _ _ => le_back f Y _ m, (e v).symm⟩
    · rintro _ ⟨w, m, rfl⟩
      obtain ⟨v, -, k⟩ := m () trivial
      exact ⟨_, ⟨v.1, v.2, rfl⟩, (e v.1).trans (congrArg _ (funext fun _ => k))⟩
  rw [eq (X := home 𝔸.h J k X) fun _ => Submodule.map_mono (le _), same, same]; exact main _ scores

end FormsAsCovers.Summit.Strong.Defect
