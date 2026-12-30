import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.Basic
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Local.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Local.EulerCharacteristic

namespace SteinbergRankThree.Picard.Cox
open GaussianFoundations Finset Filter Local Pieces

variable {Λ S Ω : Type} [AddCommMonoid Λ] [CommRing S] {C : Cox Λ S}

variable (C Ω) in
structure Slices where
  U : Filter Ω
  Y : Ω → C.Slice
  o : Ω → C.Net → ℤ
  mem (j) : ∀ᶠ ω in U, j ∈ (Y ω).F
  deep (a : C.Net →₀ ℤ) : ∀ᶠ ω in U, (Y ω).Inside (o ω + a)

namespace Slices

variable (Z : Slices Ω C) {a b : C.Net →₀ ℤ} {d e : C.Net →₀ ℕ} {s t : S}

def deg (a : C.Net →₀ ℤ) (ω) (j : (Z.Y ω).F) : ℕ := (Z.o ω j + a j).toNat

theorem deg_le (a) : ∀ᶠ ω in Z.U, Z.deg a ω ≤ (Z.Y ω).D := (Z.deep a).mono fun _ h j => Int.toNat_le.2 (h j).2

theorem deg_add (e : a + toInt d = b) : ∀ᶠ ω in Z.U, (Z.deg a ω + fun j : (Z.Y ω).F => d j) = Z.deg b ω :=
  (Z.deep a).mono fun _ h => funext fun j => by
    have h := (h j).1; simp only [deg, Pi.add_apply, ← e, Finsupp.add_apply, toInt_apply] at h ⊢; omega

theorem sec_mem (h : s ∈ C.sec (C.line d)) : ∀ᶠ ω in Z.U, s ∈ C.sec (∑ j : (Z.Y ω).F, d j • j.1.line) := by
  filter_upwards [d.support.eventually_all.2 fun j _ => Z.mem j] with ω l
  rwa [line, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset d l _ (by simp), ← sum_coe_sort] at h

def pieces : Pieces (limit Z.U fun ω => (Z.Y ω).E.L) (C.Net →₀ ℤ) where
  top a := Local.lim Z.U fun ω => (Z.Y ω).E.top (Z.deg a ω)
  bot a := Local.lim Z.U fun ω => (Z.Y ω).E.bot (Z.deg a ω)
  le _ := lim_le.2 (.of_forall fun _ => Graded.bot_le ..)

noncomputable def act (s : S) (a b : C.Net →₀ ℤ) := (exists_map (U := Z.U) fun ω => (Z.Y ω).E.act (Z.deg a ω) (Z.deg b ω) s).choose

theorem act_germ (x) : Z.act s a b (germ Z.U x) = germ Z.U fun ω => (Z.Y ω).E.act (Z.deg a ω) (Z.deg b ω) s (x ω) := (exists_map _).choose_spec x

theorem mem_top {x} : germ Z.U x ∈ Z.pieces.top a ↔ ∀ᶠ ω in Z.U, x ω ∈ (Z.Y ω).E.top (Z.deg a ω) := mem_lim

theorem mem_bot {x} : germ Z.U x ∈ Z.pieces.bot a ↔ ∀ᶠ ω in Z.U, x ω ∈ (Z.Y ω).E.bot (Z.deg a ω) := mem_lim

theorem exists_germ (m : Z.pieces.GradedSubquotient a) : ∃ x, Rep m (germ Z.U x) := germ_surjective.exists.1 (exists_rep m)

theorem exists_op (d s) : ∃ φ, s ∈ C.sec (C.line d) → Z.pieces.Induces (Z.act s) (toInt d) φ := by
  refine (em (s ∈ C.sec (C.line d))).elim (fun h => .imp (fun _ k _ => k) ?_) fun h => ⟨0, h.elim⟩
  refine exists_induces (fun a b e => germ_surjective.forall.2 fun x m => ?_) fun a b e => germ_surjective.forall.2 fun x m => ?_
  all_goals simp only [act_germ, mem_top, mem_bot] at m ⊢; filter_upwards [Z.deg_add e, Z.deg_le b, Z.sec_mem h, m] with ω
  exacts [(Z.Y ω).E.act_top, (Z.Y ω).E.act_bot]

noncomputable def op (d s) := (Z.exists_op d s).choose

theorem induces (h : s ∈ C.sec (C.line d)) : Z.pieces.Induces (Z.act s) (toInt d) (Z.op d s) := (Z.exists_op d s).choose_spec h

theorem op_add (h : s ∈ C.sec (C.line d)) (k : t ∈ C.sec (C.line d)) : Z.op d (s + t) = Z.op d s + Z.op d t := by
  refine DFunLike.ext _ _ fun v => funext fun b => ?_
  have e := sub_add_cancel b (toInt d); obtain ⟨x, r⟩ := Z.exists_germ (v (b - toInt d))
  refine (Z.induces (add_mem h k) e r).unique ((congrArg _ ?_).mp ((Z.induces h e r).add (Z.induces k e r)))
  simp only [act_germ, ← map_add, germ_eq]
  filter_upwards [Z.deg_add e, Z.deg_le b, Z.sec_mem h, Z.sec_mem k, Z.mem_top.1 r.mem] with ω e l h k m using ((Z.Y ω).E.act_add e l h k m).symm

theorem op_mul (h : s ∈ C.sec (C.line d)) (k : t ∈ C.sec (C.line e)) : Z.op (d + e) (s * t) = Z.op d s * Z.op e t := by
  refine DFunLike.ext _ _ fun v => funext fun b => ?_
  have f := sub_add_cancel b (toInt d); have g := sub_add_cancel (b - toInt d) (toInt e)
  obtain ⟨x, r⟩ := Z.exists_germ (v (b - toInt d - toInt e))
  refine (Z.induces (by rw [map_add]; exact C.mul_mem h k) (by rw [map_add]; abel) r).unique ((congrArg _ ?_).mp (Z.induces h f (Z.induces k g r)))
  simp only [act_germ, germ_eq]
  filter_upwards [Z.deg_add g, Z.deg_add f, Z.deg_le b, Z.sec_mem h, Z.sec_mem k, Z.mem_top.1 r.mem] with ω g f l h k m
  exact ((Z.Y ω).E.act_mul g f l h k m).symm

theorem op_zero (h : s ∈ C.sec (C.line d)) (k : ∀ᶠ ω in Z.U, (Z.Y ω).Kills d s) : Z.op d s = 0 := by
  refine DFunLike.ext _ _ fun v => funext fun b => ?_
  have e := sub_add_cancel b (toInt d); obtain ⟨x, r⟩ := Z.exists_germ (v (b - toInt d))
  refine (Z.induces h e r).eq_zero.2 ?_; rw [act_germ, mem_bot]
  filter_upwards [Z.deg_add e, Z.deg_le b, k, Z.mem_top.1 r.mem] with ω e l k m
  rw [← e] at l ⊢; exact k _ l _ m

theorem _root_.SteinbergRankThree.Picard.Cox.Net.x_mem_line (j : C.Net) (c) : j.x c ∈ C.sec (C.line (.single j 1)) := by
  simpa [Cox.line] using C.net_mem j.isNet c

theorem exact (j : C.Net) {v} (z : δ (fun c => Z.op (.single j 1) (j.x c)) v = 0) : ∃ w, δ (fun c => Z.op (.single j 1) (j.x c)) w = v := by
  let g (a) (I : Finset (Fin j.n)) := a + toInt (#I • Finsupp.single j 1)
  let e ω : (Z.Y ω).F → ℕ := fun i => Finsupp.single j 1 i.1
  have dg a : ∀ᶠ ω in Z.U, ∀ I, Z.deg (g a I) ω = Z.deg a ω + #I • e ω := eventually_all.2 fun I => (Z.deg_add rfl).mono fun _ => Eq.symm
  have rep {a} {v : _ → Z.pieces.All} {x : _ → _} (r : ∀ I, Rep (v I (g a I)) (germ Z.U (x I))) (I) :
      Rep (δ (fun c => Z.op (.single j 1) (j.x c)) v I (g a I)) (germ Z.U fun ω => (Z.Y ω).E.diff (Z.deg a ω) (e ω) j.x (x · ω) I) := by
    rw [δ, Finset.sum_apply]
    refine (congrArg _ ?_).mp (Rep.sum fun c m => (Z.induces (j.x_mem_line c) ?_ (r (I.erase c))).zsmul _)
    · simp only [act_germ, ← map_zsmul, ← map_sum, germ_eq]
      filter_upwards [dg a] with ω h; simp only [Graded.diff, Finset.sum_apply, Pi.smul_apply, h]
    · simp only [g, ← card_erase_add_one m, succ_nsmul, map_add, add_assoc]
  have k a : ∃ w : _ → Z.pieces.All, ∀ I, δ (fun c => Z.op (.single j 1) (j.x c)) w I (g a I) = v I (g a I) := by
    choose x r using fun I => Z.exists_germ (v I (g a I))
    have h : ∀ᶠ ω in Z.U, ∃ y : _ → _, (∀ I, y I ∈ (Z.Y ω).E.top (Z.deg (g a I) ω)) ∧
        ∀ I, x I ω - (Z.Y ω).E.diff (Z.deg a ω) (e ω) j.x y I ∈ (Z.Y ω).E.bot (Z.deg (g a I) ω) := by
      filter_upwards [dg a, Z.mem j, Z.deg_le (g a univ), eventually_all.2 fun I => Z.mem_top.1 (r I).mem,
        eventually_all.2 fun I => Z.mem_bot.1 ((rep r I).eq_zero.1 (by rw [z]; rfl))] with ω h m
      have s : e ω = Pi.single ⟨j, m⟩ 1 := funext fun i => by simp [e, Finsupp.single_apply, Pi.single_apply, Subtype.ext_iff, eq_comm]
      simp only [h, s, card_univ, Fintype.card_fin]
      exact fun l => Graded.defect_le_zero.1 ((Z.Y ω).regular ⟨j, m⟩ _ l) _
    obtain ⟨y, h⟩ := skolem.1 h
    choose m q using fun I => exists_of_mem (Z.mem_top.2 (h.mono fun _ h => h.1 I))
    refine ⟨fun I => Pi.single _ (m I), fun I => (sub_eq_zero.1 (((r I).sub (rep (x := fun I ω => y ω I) (fun I => ?_) I)).eq_zero.2 ?_)).symm⟩
    · rw [Pi.single_eq_same]; exact q I
    · rw [← map_sub, mem_bot]; exact h.mono fun _ h => h.2 I
  choose w k using k
  refine ⟨fun I b => w (b - toInt (#I • Finsupp.single j 1)) I b, funext fun I => funext fun b => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, g a I = b := ⟨_, sub_add_cancel ..⟩
  rw [← k]; simp only [δ, Finset.sum_apply, Pi.smul_apply]
  refine sum_congr rfl fun c m => congrArg _ ((Z.induces (j.x_mem_line c)).hasDeg.congr (a := g a (I.erase c)) ?_ ?_)
  · simp only [g, ← card_erase_add_one m, succ_nsmul, map_add, add_assoc]
  · simp only [g, add_sub_cancel_right]

end Slices

end SteinbergRankThree.Picard.Cox
