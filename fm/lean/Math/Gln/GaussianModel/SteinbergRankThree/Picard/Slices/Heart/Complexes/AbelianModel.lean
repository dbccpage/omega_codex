import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.AbelianModel.SubquotientFunctor
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.LongExactSequence

namespace SteinbergRankThree.Picard.Slices.Cubes
open CategoryTheory Limits

variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S] {D : ι → ℕ} (R : Pencils ι S)

structure Model (E : Graded R.sec D) where
  𝒜 : Type
  [category : SmallCategory 𝒜]
  [abelian : Abelian 𝒜]
  [ranked : Ranked 𝒜]
  M : Deg ι ⥤ 𝒜
  rank_eq {a} : a ≤ D → rank (M.obj ⟨a⟩) = E.rank a
  reg : Reg D M
  near : Near D 0 M
  act (a b) : S → ((tw a).obj M ⟶ (tw b).obj M)
  act_one (a) : act a a 1 = 𝟙 _
  act_add {a d b s t} : a + d = b → s ∈ R.sec d → t ∈ R.sec d → act a b (s + t) = act a b s + act a b t
  act_mul {a d b e c s t} : a + d = b → b + e = c → s ∈ R.sec e → t ∈ R.sec d → act a c (s * t) = act a b t ≫ act b c s
  act_eq_zero (a) {s} : s ∈ R.sec 0 → E.Kills 0 s → act a a s = 0
  act_x {a b k} : a + Pi.single k 1 = b → ∃ e : (tw (Pi.single k 1)).obj ((tw a).obj M) ≅ (tw b).obj M, ∀ c, (var k c).app _ ≫ e.hom = act a b (R.x k c)
  sub : E.Sub → Deg ι ⥤ 𝒜
  incl (A) : sub A ⟶ M
  incl_act {A B : E.Sub} {a d b s} : B.obj ≤ A.obj → a + d = b → s ∈ R.sec d → ∃ g, (tw a).map (incl B) ≫ act a b s = g ≫ (tw b).map (incl A)
  rank_sub (A) {a} : a ≤ D → rank ((sub A).obj ⟨a⟩) = A.graded.rank a
  near_sub {A : E.Sub} {η} : A.graded.Regular R.x η → Near D η (sub A)
  near_quot {A : E.Sub} {η} : A.graded.Regular R.x η → ∃ (Q : Deg ι ⥤ 𝒜) (p : M ⟶ Q) (z : incl A ≫ p = 0), (ShortComplex.mk _ _ z).ShortExact ∧ Near D η Q

attribute [instance] Model.category Model.abelian Model.ranked

open Subquot in
theorem nonempty_model {E : Graded R.sec D} (h : E.Regular R.x) : Nonempty (Model R E) := by
  let P (A : E.Sub) : Pair E := ⟨A, E.null, A.bot_le⟩
  have le (A) : P A ≤ P E.whole := ⟨A.le_top, le_rfl⟩
  have near : Near D 0 (P E.whole).functor := Pair.near h
  refine ⟨{
    𝒜 := Obj E.L, M := (P E.whole).functor, rank_eq := Pair.rank_eq, near, act := (P E.whole).act, sub A := (P A).functor, incl A := Pair.incl (le A)
    rank_sub _ := Pair.rank_eq, near_sub {A} := Pair.near (p := P A)
    reg _ _ _ _ e f w := bicartesian_of_le (CommSq.map _ ⟨Deg.hom_ext (add_comm ..)⟩) ((near e f w).trans_eq (add_zero _))
    act_one a := ?_, act_add e u v := ?_, act_mul e f u v := ?_, act_eq_zero a s u z := ?_, act_x {a b k} e := ?_
    incl_act {A B a d b s} l e u := ?_, near_quot {A η} r := ?_ }⟩
  · ext n; exact (Pair.act_app (compatible_one₂ ..) n).trans Pair.mul_one
  · ext n
    rw [NatTrans.app_add, Pair.act_app ⟨_, e, u⟩, Pair.act_app ⟨_, e, v⟩, Pair.act_app ⟨_, e, add_mem u v⟩]
    exact Pair.mul_add (e ▸ add_assoc ..) u v
  · ext n
    rw [NatTrans.comp_app, Pair.act_app ⟨_, f, u⟩, Pair.act_app ⟨_, e, v⟩, Pair.act_app ⟨_, by rw [← f, ← e]; abel, R.mul_mem u v⟩]
    exact (Pair.mul_mul le_rfl le_rfl (Fit.add ⟨_, e, v⟩ _) (Fit.add ⟨_, f, u⟩ _)).symm
  · ext n; exact (Pair.act_app ⟨0, add_zero a, u⟩ n).trans (Pair.mul_eq_zero u z)
  · have w (n) : n + a + Pi.single k 1 = n + b := e ▸ add_assoc ..
    have v (n) := congrFun ((add_right_comm ..).trans (w n))
    let i : Deg.add (Pi.single k 1) ⋙ Deg.add a ≅ Deg.add b :=
      NatIso.ofComponents (fun n => ⟨⟨0, v n.val⟩, ⟨0, fun j => (v n.val j).symm⟩, rfl, rfl⟩) fun _ => Deg.hom_ext (add_comm ..)
    refine ⟨Functor.isoWhiskerRight i (P E.whole).functor, fun c => ?_⟩
    ext n
    rw [Pair.act_app ⟨_, e, R.x_mem k c⟩, ← monomial_x R (w n.val)]
    exact ((P E.whole).functor.map_comp ((Deg.add a).map (Deg.x (k := k) rfl c)) (i.hom.app n)).symm
  · have l : P B ≤ P A := ⟨l, le_rfl⟩
    exact ⟨(P B).act a b s ≫ (tw b).map (Pair.incl l), by rw [Pair.incl_act _ ⟨d, e, u⟩, Category.assoc, ← Functor.map_comp, Pair.incl_incl]⟩
  · let Q : Pair E := ⟨E.whole, A, A.le_top⟩
    have l : P E.whole ≤ Q := ⟨le_rfl, A.bot_le⟩
    obtain ⟨z, s⟩ := Pair.shortExact (le A) l rfl rfl rfl
    exact ⟨_, _, z, s, Pair.near (Graded.Regular.quot (A := E.whole) h r R.x_mem)⟩

end SteinbergRankThree.Picard.Slices.Cubes
