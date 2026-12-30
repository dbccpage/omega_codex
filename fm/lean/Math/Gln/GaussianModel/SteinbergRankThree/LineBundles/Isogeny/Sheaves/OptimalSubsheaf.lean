import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Classes
import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.SupermodularMaxima
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ι : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ}
  {V : ι → Twist τ ν} {A B S S' : Subsheaf K ν ι} {Z : Cls ν} {φ φ' : Subsheaf K ν ι → ℝ}

variable (V A B Z φ S) in
structure IsBest : Prop where
  mem : S ∈ between V A B
  le : ∀ T ∈ between V A B, (cls V T).deg Z + φ T ≤ (cls V S).deg Z + φ S
  largest : ∀ T ∈ between V A B, (cls V S).deg Z + φ S ≤ (cls V T).deg Z + φ T → T ≤ S

theorem exists_isBest (a : Algebraic V A) (l : A ≤ B) (z : Z.Pos) {C} (c : LipschitzWith C φ) (s : ∀ S T, φ S + φ T ≤ φ (S ⊓ T) + φ (S ⊔ T)) :
    ∃ S, IsBest V A B S Z φ := by
  let F : Super (Subsheaf K ν ι) :=
    { P := (· ∈ between V A B)
      d S := (cls V S).deg Z + φ S
      nonempty := ⟨A, a, le_rfl, l⟩
      sup h k := ⟨h.1.sup k.1, le_sup_of_le_left h.2.1, sup_le h.2.2 k.2.2⟩
      inf h k := ⟨h.1.inf k.1, le_inf h.2.1 k.2.1, inf_le_of_left_le h.2.2⟩
      super {S T} h k := by linarith [h.1.super k.1 z.nonneg, s S T]
      bounded := by
        obtain ⟨b, k⟩ := Finite.exists_le fun i => (V i).cls.deg Z
        refine ⟨|b| * rk (⊤ : Subsheaf K ν ι) + (φ ⊥ + C * rk (⊤ : Subsheaf K ν ι)), fun S h => ?_⟩
        grw [h.1.deg_le z.nonneg fun i => (k i).trans (le_abs_self b), c.le_add_mul S ⊥, dist_comm, dist_of_le bot_le, rk_bot, sub_zero, le_top (a := S)]
      closed b := isClosed_iff_frequently.2 fun S h => by
        have k (ε) (p : 0 < ε) := isClosed_iff_frequently.1 (isClosed_algebraic (V := V) z (b - φ S - ε)) S <|
          (h.and_eventually ((c.continuous.tendsto S).eventually_le_const (lt_add_of_pos_right _ p))).mono fun T h => ⟨h.1.1.1, by linarith [h.1.2, h.2]⟩
        exact ⟨⟨(k 1 one_pos).1, isClosed_iff_frequently.1 isClosed_Icc S (h.mono fun _ h => h.1.2)⟩,
          le_of_forall_pos_le_add fun ε p => by linarith [(k ε p).2]⟩ }
  have e := F.H_eq 0
  exact ⟨F.best 0, F.best_mem 0, fun T m => by simpa [e] using F.le_H m 0, fun T m h => F.le_best m (by simpa [Super.gap, e])⟩

theorem IsBest.mono (h : IsBest V A B S Z φ) (h' : IsBest V A B S' Z φ') (z : Z.Nonneg) (s : φ S + φ' S' ≤ φ (S ⊓ S') + φ' (S ⊔ S')) : S ≤ S' :=
  le_sup_left.trans <| h'.largest _ ⟨h.mem.1.sup h'.mem.1, le_sup_of_le_left h.mem.2.1, sup_le h.mem.2.2 h'.mem.2.2⟩ <| by
    linarith [h.mem.1.super h'.mem.1 z, h.le _ ⟨h.mem.1.inf h'.mem.1, le_inf h.mem.2.1 h'.mem.2.1, inf_le_of_left_le h.mem.2.2⟩]
