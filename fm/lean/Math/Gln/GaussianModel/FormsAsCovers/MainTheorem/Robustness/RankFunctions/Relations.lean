import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.SubmoduleClosure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.SubquotientRank

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix
open Summit.Near (EvenSiteBaseChange)
open Weak (Degrees Rows ample)
open Products.Rough (ex dm Finite' ex_map ex_eq ex_of_le ex_mono dim_submodule_mono dim_map_eq_sub_dim_inf_ker ex_triangle ex_nonneg ex_map_le ex_comap_le)
open CategoryTheory
open RamanujanBound (GrMod)
open Products.Rough (HasLengths pre hom_act)

variable {P K L : Type} [Divisors P] [OpField K] [OpField L] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {a b c e h : Deg H}

local notation "𝐡" => Tests.Space.polar H

theorem convex_nsmul (c : IsConvex e.1) (k : ℕ) : IsConvex (k • e).1 := Nat.cast_smul_eq_nsmul ℝ k e ▸ Divisors.smul_mem k.cast_nonneg c

theorem ample_ray (g : ample H a) (c : IsConvex e.1) (k : ℕ) : ample H (a + k • e) := (ample H).add g (convex_nsmul c k)

section
variable {V W : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] (Z : Submodule Kᵐᵒᵖ (V × W)) {S S' : Submodule Kᵐᵒᵖ V} {U U' : Submodule Kᵐᵒᵖ W}

def fwd (S : Submodule Kᵐᵒᵖ V) : Submodule Kᵐᵒᵖ W := (Z ⊓ S.comap (.fst ..)).map (.snd ..)

def bwd (U : Submodule Kᵐᵒᵖ W) : Submodule Kᵐᵒᵖ V := (Z ⊓ U.comap (.snd ..)).map (.fst ..)

variable {Z}

theorem mem_fwd {w} : w ∈ fwd Z S ↔ ∃ v ∈ S, (v, w) ∈ Z := by simp [fwd, and_comm]

theorem mem_relationPreimage_iff {v} : v ∈ bwd Z U ↔ ∃ w ∈ U, (v, w) ∈ Z := by simp [bwd, and_comm]

theorem fwd_mono (l : S ≤ S') : fwd Z S ≤ fwd Z S' := Submodule.map_mono (inf_le_inf_left _ (Submodule.comap_mono l))

theorem relationPreimage_mono_right (l : U ≤ U') : bwd Z U ≤ bwd Z U' := Submodule.map_mono (inf_le_inf_left _ (Submodule.comap_mono l))

theorem ex_fwd_le [Finite' K V] : ex (fwd Z S) (fwd Z S') ≤ ex S S' :=
  ENNReal.toReal_mono (Rk.ne_top _ _) ((Rk.map_le ..).trans ((Rk.inf_inf ..).trans (by simpa using Rk.comap_le (.fst Kᵐᵒᵖ V W) S S')))

theorem excess_relationPreimage_le [Finite' K W] : ex (bwd Z U) (bwd Z U') ≤ ex U U' :=
  ENNReal.toReal_mono (Rk.ne_top _ _) ((Rk.map_le ..).trans ((Rk.inf_inf ..).trans (by simpa using Rk.comap_le (.snd Kᵐᵒᵖ V W) U U')))

end

variable {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {m n : Deg H → ℕ} {R : Rows K (ample H) m Y.all.sec} {R' : Rows K (ample H) n Y.all.sec}

variable (M R) in
structure Rel where
  row (a : Deg H) : Submodule Kᵐᵒᵖ (M.obj a × (Fin (m a) → K))
  one {a : Deg H} {v w} : (v, w) ∈ row a → R.act a a 1 *ᵥ w = w
  mem {a b : Deg H} {s v w} : ample H a → ample H b → s ∈ Y.all.sec ↑(b - a) → (v, w) ∈ row a → (M.act a b (Y.all.of (b - a) s) v, R.act a b s *ᵥ w) ∈ row b

namespace Rel
variable (Z : Rel M R)

abbrev image (S : Products.GradedSubmodules M) (a) := fwd (Z.row a) (S.1 a)

theorem keeps (S) : R.Keeps (Z.image S) := ⟨fun _ m => (mem_fwd.1 m).elim fun _ h => Z.one h.2, fun {a b s v} _ _ m n => by
  by_cases g : ample H a ∧ ample H b; swap; simp [R.off s g]
  obtain ⟨v, i, r⟩ := mem_fwd.1 n
  exact mem_fwd.2 ⟨_, Products.GradedSubmodules.act_mem S i .., Z.mem g.1 g.2 m r⟩⟩

def pull (U : ∀ a, Submodule Kᵐᵒᵖ (Fin (m a) → K)) : Products.GradedSubmodules M :=
  ⟨fun a => ⨅ (b) (_ : ample H b) (s) (_ : s ∈ Y.all.sec ↑(b - a)), (bwd (Z.row b) (U b)).comap (M.act a b (Y.all.of (b - a) s)).hom, fun a b x v h => by
    obtain ⟨s, m, e⟩ := Summit.Model.exists_part a b x
    simp only [Submodule.mem_comap, Submodule.mem_iInf] at h ⊢
    exact fun c g t n => by simpa [e, ← Tests.Filtration.act_of M m n] using h c g _ (Y.all.mul_mem_sub m n)⟩

theorem mem_pull {U v} : v ∈ (Z.pull U).1 a ↔ ∀ b, ample H b → ∀ s ∈ Y.all.sec ↑(b - a), M.act a b (Y.all.of (b - a) s) v ∈ bwd (Z.row b) (U b) := by
  simp only [pull, Submodule.mem_comap, Submodule.mem_iInf]

theorem pull_mono {U V} (l : U ≤ V) : Z.pull U ≤ Z.pull V := fun _ _ h => Z.mem_pull.2 fun b g s m => relationPreimage_mono_right (l b) (Z.mem_pull.1 h b g s m)

theorem pull_eq {U} (k : R.Keeps U) (g : ample H a) : (Z.pull U).1 a = bwd (Z.row a) (U a) := by
  refine Submodule.ext fun v => Z.mem_pull.trans ⟨fun h => by simpa [Tests.Filtration.of_one] using h a g 1 (R.one a), fun h b g' s m => ?_⟩
  obtain ⟨w, i, r⟩ := mem_relationPreimage_iff.1 h
  exact mem_relationPreimage_iff.2 ⟨_, k.mem (Weak.isConvex_of_ample g) (Weak.isConvex_of_ample g') m i, Z.mem g g' m r⟩

def comap (f : M' ⟶ M) : Rel M' R :=
  ⟨fun a => (Z.row a).comap ((f.app a).hom.prodMap .id), Z.one, fun p q m r => show (f.app _ _, _) ∈ Z.row _ from hom_act f .. ▸ Z.mem p q m r⟩

def map (f : M ⟶ M') : Rel M' R := ⟨fun a => (Z.row a).map ((f.app a).hom.prodMap .id), by rintro _ _ _ ⟨_, r, ⟨⟩⟩; exact Z.one r,
  by rintro _ _ _ _ _ p q m ⟨_, r, ⟨⟩⟩; exact ⟨_, Z.mem p q m r, Prod.ext (hom_act f ..) rfl⟩⟩

theorem image_comap (f : M' ⟶ M) (S) : (Z.comap f).image S = Z.image (Products.GradedSubmodules.map f S) := by
  ext; simp [mem_fwd, comap, Products.Rough.map_apply]

theorem image_map (f : M ⟶ M') (S) : (Z.map f).image S = Z.image (pre f S) := by
  ext; simp [mem_fwd, map, Products.Rough.pre_apply, and_comm]

def join (Z' : Rel M R') {Q : Rows K (ample H) (fun a => m a + n a) Y.all.sec}
    (h : ∀ {a b : Deg H} {s}, s ∈ Y.all.sec ↑(b - a) → ∀ v, left (Q.act a b s *ᵥ v) = R.act a b s *ᵥ left v ∧ right (Q.act a b s *ᵥ v) = R'.act a b s *ᵥ right v) : Rel M Q where
  row a := (Z.row a).comap (.prodMap .id left) ⊓ (Z'.row a).comap (.prodMap .id right)
  one r := split.injective (Prod.ext ((h (R.one _) _).1.trans (Z.one r.1)) ((h (R.one _) _).2.trans (Z'.one r.2)))
  mem {a b s v w} p q m r := ⟨(congrArg (fun x => (_, x) ∈ Z.row b) (h m w).1).mpr (Z.mem p q m r.1), (congrArg (fun x => (_, x) ∈ Z'.row b) (h m w).2).mpr (Z'.mem p q m r.2)⟩

end Rel

namespace Space
variable [Fact (X.IsBig H)] {A B : Space H 𝕋} {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {E F : 𝕋.base.flat.Mod H}

abbrev join (Z : Rel M A.R) (Z' : Rel M B.R) : Rel M (A.sum B).R := Z.join Z' fun _ v => ⟨(fst A B).comm _ v, (snd A B).comm _ v⟩

variable (R : Rel E A.rows) (R' : Rel F B.rows)

abbrev prod : Rel (pair E F) (A.sum B).rows := (R.comap first).join (R'.comap second) fun {a b s} m v => by
  by_cases g : ample H a ∧ ample H b
  exacts [⟨(fst A B).rows g.1 g.2 m v, (snd A B).rows g.1 g.2 m v⟩, by simp only [Rows.off _ s g, zero_mulVec, map_zero, and_self]]

theorem pull_both (U : A.Fam) (V : B.Fam) : (prod R R').pull ((A.sum B).cl fun a => both (U a) (V a)) = pre first (R.pull (A.cl U)) ⊓ pre second (R'.pull (B.cl V)) := by
  have key b v : v ∈ bwd ((prod R R').row b) ((A.sum B).cl (fun a => both (U a) (V a)) b) ↔ v.1 ∈ bwd (R.row b) (A.cl U b) ∧ v.2 ∈ bwd (R'.row b) (B.cl V b) := by
    rw [cl_both, mem_relationPreimage_iff, mem_relationPreimage_iff, mem_relationPreimage_iff]
    refine ⟨fun ⟨_, m, r⟩ => ⟨⟨_, m.1, r.1⟩, _, m.2, r.2⟩, fun ⟨⟨x, m, r⟩, y, n, s⟩ => ?_⟩
    obtain ⟨w, ⟨⟩⟩ := split.surjective (x, y)
    exact ⟨w, ⟨m, n⟩, r, s⟩
  refine Products.GradedSubmodules.ext fun a => Submodule.ext fun v => (prod R R').mem_pull.trans (.trans ?_ (R.mem_pull.and R'.mem_pull).symm)
  simp only [key, forall_and]; rfl

attribute [local irreducible] cl rows

variable (Z : Rel M A.R) (Z' : Rel M B.R)

abbrev graph : (A.sum B).Fam := (join Z Z').image ⊤

abbrev over₁ : B.Fam := (snd A B).map (graph Z Z')

abbrev over₀ : B.Fam := (snd A B).map ((fst A B).part (graph Z Z') (Z.image ⊥))

omit [Fact (X.IsBig H)] in
theorem over_le [HasLengths M] (a) : letI r := dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)) - ex (Z.image ⊤ a) (Z.image ⊥ a)
    ex (Z'.image ⊤ a) (over₁ Z Z' a) ≤ r ∧ ex (over₀ Z Z' a) (Z'.image ⊥ a) ≤ r := by
  have h₁ : ex (Z'.image ⊤ a) (over₁ Z Z' a) ≤ ex ⊤ (bwd (Z.row a) ⊤) := le_trans (ex_mono le_rfl fun y m => by
    obtain ⟨v, m, s⟩ := mem_fwd.1 m
    obtain ⟨x, -, r⟩ := mem_relationPreimage_iff.1 m
    obtain ⟨w, ⟨⟩⟩ := split.surjective (x, y)
    exact ⟨w, mem_fwd.2 ⟨v, trivial, r, s⟩, rfl⟩) ex_fwd_le
  have h₂ : ex (Z.image ⊤ a) (Z.image ⊥ a) ≤ dm (bwd (Z.row a) ⊤) :=
    le_trans (ex_mono (U' := fwd (Z.row a) (bwd (Z.row a) ⊤)) (fun x m => mem_fwd.2 ((mem_fwd.1 m).imp fun _ h => ⟨mem_relationPreimage_iff.2 ⟨x, trivial, h.2⟩, h.2⟩)) le_rfl) ex_fwd_le
  have h₃ : ex (over₀ Z Z' a) (Z'.image ⊥ a) ≤ dm (bwd (Z.row a) (Z.image ⊥ a)) := le_trans (ex_mono (by
    rintro _ ⟨w, ⟨m, n⟩, rfl⟩; exact mem_fwd.2 ((mem_fwd.1 m).imp fun _ h => ⟨mem_relationPreimage_iff.2 ⟨_, n, h.2.1⟩, h.2.2⟩)) le_rfl) ex_fwd_le
  have h₄ : ex (Z.image ⊤ a) (Z.image ⊥ a) ≤ ex ⊤ (bwd (Z.row a) (Z.image ⊥ a)) := le_trans (ex_mono le_rfl fun x m => by
    obtain ⟨v, m, r⟩ := mem_fwd.1 m
    obtain ⟨y, m, s⟩ := mem_relationPreimage_iff.1 m
    exact (Submodule.sub_mem_iff_left _ m).1 (mem_fwd.2 ⟨v - v, sub_self v, sub_mem r s⟩)) ex_fwd_le
  rw [ex_of_le le_top] at h₁ h₄
  exact ⟨by linarith only [h₁, h₂], by linarith only [h₃, h₄]⟩

set_option maxHeartbeats 800000 in
theorem rel_le (_ : HasLengths E) (_ : HasLengths F) (g : ample H a) (single : R'.image ⊥ a ≤ B.cl (Z'.image ⊥) a) : letI T := ((prod R R').pull ((A.sum B).cl (graph Z Z'))).1 a
    ex ((R.pull (A.cl (Z.image ⊤))).1 a) (T.map (.fst ..)) +
      ex (T ⊓ (bwd (R'.row a) (B.cl (Z'.image ⊥) a)).comap (.snd ..)) (((R.pull (A.cl (Z.image ⊥))).1 a).comap (.fst ..)) + ex (B.cl (Z'.image ⊤) a) (B.cl (Z'.image ⊥) a) ≤
    ex (A.cl (Z.image ⊤) a) (A.cl (Z.image ⊥) a) + ex (B.cl (Z'.image ⊤) a) (R'.image ⊤ a) + ex (B.cl (Z'.image ⊤) a) (B.cl (over₁ Z Z') a) +
      ex (B.cl (over₀ Z Z') a) (B.cl (Z'.image ⊥) a) := by
  have c := Weak.isConvex_of_ample g
  have k : (A.sum B).R.Keeps (graph Z Z') := Rel.keeps ..
  rw [Rel.pull_eq _ (keeps_cl k).1 g, Rel.pull_eq _ (keeps_cl (Z.keeps _)).1 g, Rel.pull_eq _ (keeps_cl (Z.keeps _)).1 g]
  have onto := (snd A B).coker_le k g
  have ker := (fst A B).ker_le k (Z.keeps ⊥) c
  have part := (snd A B).map_cl ((fst A B).keeps_part k (Z.keeps ⊥)) c
  have top₁ := ((fst A B).map_cl k c).trans (cl_mono (V := Z.image ⊤) (by rintro _ _ ⟨w, m, rfl⟩; exact mem_fwd.2 ((mem_fwd.1 m).imp fun _ => .imp_right And.left)))
  have top₂ := ((snd A B).map_cl k c).trans (cl_mono (V := Z'.image ⊤) (by rintro _ _ ⟨w, m, rfl⟩; exact mem_fwd.2 ((mem_fwd.1 m).imp fun _ => .imp_right And.right)))
  have bot : A.cl (Z.image ⊥) a ≤ ((A.sum B).cl (graph Z Z') a).map ((fst A B).lin a) := fun x m => by
    obtain ⟨w, e⟩ := split.surjective (x, (0 : Fin (B.n a) → _))
    refine ⟨w, cl_mono (U := fun a => both (Z.image ⊥ a) ((⊥ : B.Fam) a)) (fun b w m => ?_) (cl_both.ge (show split w ∈ Submodule.prod (A.cl (Z.image ⊥) a) (B.cl ⊥ a) by rw [e]; exact ⟨m, zero_mem _⟩)), congrArg Prod.fst e⟩
    obtain ⟨_, rfl, r⟩ := mem_fwd.1 m.1
    exact mem_fwd.2 ⟨0, trivial, r, show (0, right w) ∈ Z'.row b from (show right w = 0 from m.2) ▸ zero_mem _⟩
  revert single onto ker top₁ top₂ bot
  generalize (A.sum B).cl (graph Z Z') a = W, A.cl (Z.image ⊤) a = U, A.cl (Z.image ⊥) a = U', B.cl (Z'.image ⊤) a = V, B.cl (Z'.image ⊥) a = V'
  intro single onto ker top₁ top₂ bot
  let f := (fst A B).lin (K := 𝕋.base.flat.C) a; let s := (snd A B).lin (K := 𝕋.base.flat.C) a
  have h₁ : ex (bwd (R.row a) U) ((bwd ((prod R R').row a) W).map (.fst ..)) ≤ ex U ((W ⊓ (R'.image ⊤ a).comap s).map f) := le_trans (ex_mono le_rfl fun x m => by
    obtain ⟨_, ⟨w, ⟨i, j⟩, rfl⟩, r⟩ := mem_relationPreimage_iff.1 m
    obtain ⟨y, -, t⟩ := mem_fwd.1 j
    exact ⟨(x, y), mem_relationPreimage_iff.2 ⟨w, i, r, t⟩, rfl⟩) excess_relationPreimage_le
  have h₂ : ex ((bwd ((prod R R').row a) W ⊓ (bwd (R'.row a) V').comap (.snd ..)).map (.fst ..)) (bwd (R.row a) U') ≤ ex ((W ⊓ V'.comap s).map f) U' := le_trans (ex_mono (by
    rintro _ ⟨x, ⟨m, n⟩, rfl⟩
    obtain ⟨⟨w, i, r, t⟩, y, j, u⟩ := And.intro (mem_relationPreimage_iff.1 m) (mem_relationPreimage_iff.1 n)
    exact mem_relationPreimage_iff.2 ⟨_, ⟨w, ⟨i, (Submodule.sub_mem_iff_left _ j).1 (single (mem_fwd.2 ⟨x.2 - x.2, sub_self _, (R'.row a).sub_mem t u⟩))⟩, rfl⟩, r⟩) le_rfl) excess_relationPreimage_le
  have h₃ := (ex_map_le f W (W ⊓ (R'.image ⊤ a).comap s)).trans ((Rk.real_self_inf ..).trans_le ((ex_map ..).symm.trans_le (ex_mono top₂ le_rfl)))
  have h₄ := ((ex_triangle ((W ⊓ U'.comap f).map s) _ V').trans (add_le_add ((ex_map_le ..).trans ker) (ex_mono part le_rfl)))
  have h₅ := ex_map f W U'; have h₆ := ex_map s W V'
  rw [ex_map, ex_map, ex_eq (W ⊓ _), inf_right_comm W] at h₂
  rw [ex_map, ex_eq (W ⊓ _)] at h₄
  rw [ex_eq W] at h₅ h₆
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, onto, ex_triangle U (W.map f) ((W ⊓ (R'.image ⊤ a).comap s).map f), ex_of_le top₁, ex_of_le bot, ex_of_le (bot.trans top₁),
    ex_triangle V (W.map s) V', ex_triangle V (B.cl (over₁ Z Z') a) (W.map s)]

end Space

structure RowwiseApproximation [Fact (X.IsBig H)] (h : Deg H) (N : ℕ) (η : ℝ) (M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) {F : 𝕋.base.flat.Mod H} (S : Products.GradedSubmodules F)
    {A : Space H 𝕋} (Z : Rel M A.R) (R : Rel F A.rows) (n : ℕ) (a : Deg H) : Prop where
  old : dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)) ≤ ex (Z.image ⊤ a) (Z.image ⊥ a) + η
  new : |ex (A.cl (Z.image ⊤) a) (A.cl (Z.image ⊥) a) - dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a))| ≤ η
  top : bwd (R.row a) (A.cl (Z.image ⊤) a) = ⊤
  bot : bwd (R.row a) (A.cl (Z.image ⊥) a) = S.1 a
  single : R.image ⊥ a ≤ A.cl (Z.image ⊥) a
  onto : ex (A.cl (Z.image ⊤) a) (R.image ⊤ a) ≤ η
  quot ⦃V⦄ : A.R.Keeps V → d + 1 ≤ n → ex (A.cl (Z.image ⊤) a) (A.cl V a) ≤ (d + 2) ^ N * ex (Z.image ⊤ ((d + 1) • h)) (V _)
  sub ⦃V k⦄ : A.R.Keeps V → k ∈ Set.Ioc n N → ex (A.cl V a) (A.cl (Z.image ⊥) a) ≤ (d + 2) ^ N * (ex (V (k • h)) (Z.image ⊥ _) + η)

def Linked [Fact (X.IsBig H)] (h : Deg H) (N : ℕ) (η : ℝ) (M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) {F : 𝕋.base.flat.Mod H} (S : Products.GradedSubmodules F) : Prop :=
  ∃ (A : Space H 𝕋) (Z : Rel M A.R) (R : Rel F A.rows), ∀ n ∈ Set.Icc 1 N, RowwiseApproximation h N η M S Z R n (n • h)

end FormsAsCovers.Summit.Robustness.Values
