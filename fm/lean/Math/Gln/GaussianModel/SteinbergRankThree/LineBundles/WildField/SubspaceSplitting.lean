import Gln.GaussianModel.Foundations.Ultralimits.SubquotientRank
import Gln.GaussianModel.Foundations.Ultralimits.Product

noncomputable section

namespace SteinbergRankThree.Bundles.DeFinettiTheory

open GaussianFoundations Lin.Sub

variable {M N : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

structure Formula (M : Lin) (ι : Type) where
  {μ κ : Type}
  [finite_μ : Finite μ]
  [finite_κ : Finite κ]
  X : M.Sub κ
  f : Mat μ κ
  p : Mat μ ι

attribute [instance] Formula.finite_μ Formula.finite_κ

def Formula.eval (A : Formula M ι) (φ : Lax M N) : N.Sub ι := ((φ A.X).comap A.f).map A.p

theorem Formula.rk_eval [Ranked N] (A : Formula M ι) (φ : Lax M N) :
    rk (A.eval φ) = rk ((φ A.X).comap A.f) - rk ((φ (A.X.prod (⊥ : M.Sub ι))).comap (A.f.pair A.p)) := by
  rw [← rk_exact A.p ((φ A.X).comap A.f), show (φ (A.X.prod (⊥ : M.Sub ι))).comap (A.f.pair A.p) = (φ A.X).comap A.f ⊓ ker A.p by ext; simp]
  simp [eval]

def formulas {I : Type} {N : I → Lin} (φ : ∀ i, Lax M (N i)) : Families N where
  Mem {ι} _ Y := ∃ A : Formula M ι, ∀ i, A.eval (φ i) = Y i
  top {ι} _ := ⟨⟨(⊤ : M.Sub ι), (1 : Mat ι ι), 1⟩, by simp [Formula.eval]⟩
  inf {ι} _ _ _ := fun ⟨A, a⟩ ⟨B, b⟩ => ⟨⟨(A.X.prod B.X).prod (⊥ : M.Sub ι),
    .pair (.pair (A.f.comp .fst) (B.f.comp .snd)) (A.p.comp .fst - B.p.comp .snd), A.p.comp .fst⟩, fun i => by
      ext x; simp [← a, ← b, Formula.eval, sub_eq_zero]
      refine ⟨fun ⟨y, ⟨⟨h, k⟩, e⟩, r⟩ => ⟨⟨_, h, r⟩, _, k, ?_⟩, fun ⟨⟨y, h, r⟩, z, k, s⟩ => ⟨Sum.elim y z, ⟨⟨h, k⟩, ?_⟩, r⟩⟩
      · ext j; symm; simpa [← r, sub_eq_zero] using congrFun e j
      · ext j; simp [r, s]⟩
  map {_ _ _ _ f _} := fun ⟨A, a⟩ => ⟨⟨A.X, A.f, f.comp A.p⟩, fun i => by simp [← a, Formula.eval, Lin.Sub.map_map]⟩
  comap {_ κ _ _ f _} := fun ⟨A, a⟩ => ⟨⟨A.X.prod (⊥ : M.Sub κ), .pair (A.f.comp .fst) (A.p.comp .fst - f.comp .snd), .snd⟩, fun i => by
    ext x; simp [← a, Formula.eval]
    refine ⟨fun ⟨y, ⟨h, e⟩, r⟩ => ⟨_, h, ?_⟩, fun ⟨y, h, r⟩ => ⟨Sum.elim y x, ⟨h, ?_⟩, rfl⟩⟩
    · ext j; simpa [← r, sub_eq_zero] using congrFun e j
    · ext j; simp [r]⟩

theorem formulas_value {I : Type} {N : I → Lin} (φ : ∀ i, Lax M (N i)) (X : M.Sub ι) : formulas φ fun i => φ i X :=
  ⟨⟨X, (1 : Mat ι ι), 1⟩, by simp [Formula.eval]⟩

theorem formulas_eval {I : Type} {N : I → Lin} (φ : ∀ i, Lax M (N i)) (A : Formula M ι) : formulas φ fun i => A.eval (φ i) := ⟨A, fun _ => rfl⟩

theorem left_map (f : Mat ι κ) (Y : N.Sub ι) : (Y.map f).left α = (Y.left α).map (Subquot.mat α f) := by
  ext x; simp only [mem_left, mem_map, Subquot.mat_app]
  refine ⟨fun h => ?_, fun ⟨y, m, e⟩ a => ⟨_, m a, by simp [← e]⟩⟩
  choose y m e using h
  exact ⟨fun p => y p.2 p.1, m, by simp [e]⟩

variable [Ranked N]

def Free (Y : N.Sub ι) (B : N.Sub α) : Prop := rk (Y.tens B) = rk Y * rk B

theorem Free.symm {Y : N.Sub ι} {B : N.Sub α} (h : Free Y B) : Free B Y := by
  rw [Free, mul_comm, ← h, ← rk_reindex (.prodComm α ι)]; congr 1; ext; simp [and_comm]

theorem free_of_not {Y : N.Sub ι} {B : N.Sub α} (h : ¬(⊥ < B ∧ B < ⊤)) : Free Y B := by
  obtain rfl | rfl : B = ⊥ ∨ B = ⊤ := by simpa [bot_lt_iff_ne_bot, lt_top_iff_ne_top, or_iff_not_imp_left] using h
  · rw [Free, show Y.tens (⊥ : N.Sub α) = ⊥ from le_bot_iff.1 fun x m => funext fun p => congrFun ((mem_tens.1 m).2 p.1) p.2]; simp
  · rw [Free, show Y.tens (⊤ : N.Sub α) = Y.left α by ext; simp]; simp [mul_comm]

variable {B : N.Sub α} (h : ⊥ < B ∧ B < ⊤) {Y : N.Sub ι}

def piece : Bool → Subquot N α
  | true => ⟨⊥, B, h.1⟩
  | false => ⟨B, ⊤, h.2⟩

theorem size_sub : (piece h true).size = rk B := by simp [piece, Subquot.size]

theorem size_quot : (piece h false).size = Nat.card α - rk B := by simp [piece, Subquot.size]

theorem rk_sub (Y : N.Sub ι) : rk B * rk ((piece h true).lax Y) = rk (Y.tens B) := by
  rw [← size_sub h, Subquot.lax_apply, Subquot.rk_induce, show (piece h true).bot.right ι = ⊥ by ext; simp [piece, funext_iff]]
  simp [piece, tens]

theorem rk_quot (Y : N.Sub ι) : (Nat.card α - rk B) * rk ((piece h false).lax Y) = Nat.card α * rk Y - rk (Y.tens B) := by
  rw [← size_quot h, Subquot.lax_apply, Subquot.rk_induce, show (piece h false).top.right ι = ⊤ by ext; simp [piece]]
  simp [piece, tens]

include h in
theorem weights : 0 < rk B ∧ 0 < Nat.card α - rk B := ⟨size_sub h ▸ Subquot.size_pos _, size_quot h ▸ Subquot.size_pos _⟩

theorem Free.rk_lax (i : Free Y B) : ∀ b, rk ((piece h b).lax Y) = rk Y
  | true => mul_left_cancel₀ (weights h).1.ne' (by rw [rk_sub, i, mul_comm])
  | false => mul_left_cancel₀ (weights h).2.ne' (by rw [rk_quot, i]; ring)

theorem free_of_le (l : ∀ b, rk ((piece h b).lax Y) ≤ rk Y) : Free Y B := by
  unfold Free; nlinarith [weights h, l true, l false, rk_sub h Y, rk_quot h Y]

theorem free_of_ge (l : ∀ b, rk Y ≤ rk ((piece h b).lax Y)) : Free Y B := by
  unfold Free; nlinarith [weights h, l true, l false, rk_sub h Y, rk_quot h Y]

theorem lax_map {f : Mat ι κ} (i : Free Y B) (k : Free (Y ⊓ ker f) B) (m : Free (Y.map f) B) :
    ∀ b, (piece h b).lax (Y.map f) = ((piece h b).lax Y).map f
  | false => by rw [Subquot.lax_apply, left_map, Subquot.induce_map _ _ fun _ _ => by simp [piece]]; rfl
  | true => by
    have : (piece h true).lax Y ⊓ ker f ≤ (piece h true).lax (Y ⊓ ker f) := fun y ⟨a', e⟩ => by
      obtain ⟨t, a, rfl⟩ := (Subquot.mem_induce _).1 a'
      replace e : f.app _ = 0 := e
      rw [← Subquot.cls_app, Subquot.cls_eq_zero, Subquot.flat_app] at e
      refine (Subquot.mem_induce _).2 ⟨t, mem_left.2 fun c => ⟨mem_left.1 a c, funext fun j => ?_⟩, rfl⟩
      simpa using congrFun (mem_bot.1 (mem_right.1 e j)) c
    refine (eq_of_le_of_rk_le (Lax.map_le ..) ?_).symm
    linarith [rk_mono this, rk_exact f Y, rk_exact f ((piece h true).lax Y), i.rk_lax h true, k.rk_lax h true, m.rk_lax h true]

theorem free_eval {φ : Lax M N}
    (e : ∀ (b) {μ κ : Type} [Finite μ] [Finite κ] (f : Mat μ κ) (X), rk (((piece h b).lax (φ X)).comap f) = rk ((φ X).comap f))
    (A : Formula M ι) : Free (A.eval φ) B := by
  have i : Free ((φ A.X).comap A.f) B := free_of_le h fun b => (rk_mono (Lax.comap_le ..)).trans (e ..).le
  refine free_of_ge h fun b => ?_
  have k := eq_of_le_of_rk_le ((piece h b).lax.comap_le (φ A.X) A.f) (by rw [e, i.rk_lax])
  calc _ = rk (A.eval ((piece h b).lax.comp φ)) := by simp only [A.rk_eval, Lax.comp_apply, e]
    _ ≤ _ := rk_mono (by rw [Formula.eval, Lax.comp_apply, ← k]; exact Lax.map_le ..)

end SteinbergRankThree.Bundles.DeFinettiTheory
