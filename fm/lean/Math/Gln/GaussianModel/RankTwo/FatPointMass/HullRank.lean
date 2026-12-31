import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Hull
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions

noncomputable section
namespace RankTwoForms.Mass
open GaussianFoundations Lin.Sub Finset

def ev (a : ℕ) (t : ℤ) : Mat (Fin a) Unit := .of (fun x _ => ∑ i, t ^ i.1 • x i) (by intros; simp)

def evaluationMatrix (a n : ℕ) : Mat (Fin a) (Fin n × Unit) := ⟨fun j => (ev a j.1.1).row ()⟩

def mul (a : ℕ) (t : ℤ) : Mat (Fin a) (Fin (a + 1)) :=
  .of (fun {M} _ x i => Fin.cons (α := fun _ => M) 0 x i - t • Fin.snoc (α := fun _ => M) x 0 i) fun g x i => by
    rw [map_sub, map_zsmul]; congr 1
    · cases i using Fin.cases <;> simp
    · cases i using Fin.lastCases <;> simp

section
variable {M : Type} [AddCommGroup M] {a : ℕ}

theorem ev_mul (s t : ℤ) (x : Fin a → M) : (ev _ s).app ((mul a t).app x) = (s - t) • (ev a s).app x := by
  ext
  simp only [ev, mul, Mat.of_app, smul_sub, sum_sub_distrib, sub_smul, Pi.sub_apply, Pi.smul_apply]
  congr 1
  · simp [Fin.sum_univ_succ, smul_sum, pow_succ', mul_smul]
  · simp [Fin.sum_univ_castSucc, smul_sum, smul_comm t]

theorem exists_quotient (N : AddSubgroup M) (t : ℤ) (x : Fin (a + 1) → M) (h : ∀ i, x i ∈ N) :
    ∃ q : Fin a → M, (∀ i, q i ∈ N) ∧ ∀ i, Fin.cons (α := fun _ => M) (∑ i, t ^ i.1 • x i) q i - t • Fin.snoc (α := fun _ => M) q 0 i = x i := by
  induction a with
  | zero => exact ⟨0, by simp, by simp [Fin.snoc]⟩
  | succ a ih =>
    obtain ⟨q, m, e⟩ := ih (x ·.succ) fun _ => h _
    refine ⟨Fin.cons (∑ i : Fin (a + 1), t ^ i.1 • x i.succ) q, Fin.cases ?_ m, Fin.cases ?_ fun i => ?_⟩
    · rw [Fin.cons_zero]; exact sum_mem fun _ _ => zsmul_mem (h _) _
    · rw [Fin.sum_univ_succ (n := a + 1)]; simp [smul_sum, pow_succ', mul_smul]
    · rw [← Fin.cons_snoc_eq_snoc_cons, Fin.cons_succ, Fin.cons_succ, e]

end

variable {K : Lin} {P : Type} {a n : ℕ}

def relations (a : ℕ) (A : Fin n → K.Sub Unit) : K.Sub (Fin a) := (pi A).comap (evaluationMatrix a n)

theorem mem_relations {A : Fin n → K.Sub Unit} {x} : x ∈ relations a A ↔ ∀ j, (ev a j.1).app x ∈ A j := mem_pi

theorem relations_snoc (A : P → K.Sub Unit) (z : Fin n → P) (y) :
    relations a (fun j => A (Fin.snoc (α := fun _ => P) z y j)) = relations a (fun j => A (z j)) ⊓ (A y).comap (ev a n) := by
  ext; simp [mem_relations, Fin.forall_fin_succ']

theorem map_ev_le (N : K.Sub Unit) (t) : (N.pow (Fin a)).map (ev a t) ≤ N := by
  rintro _ ⟨x, m, rfl⟩
  convert sum_mem (t := univ) fun i _ => zsmul_mem (mem_pow.1 m i) (t ^ i.1)
  ext; simp [ev]

variable [Ranked K] (w : Weight P) (N : K.Sub Unit) (A : P → K.Sub Unit) {Λ : ℝ}

theorem excess_comap₄ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : K.Sub ι) (Y) : exc X (Y.comap f) = exc (X.map f) Y := by
  have a := rk_exact f X; have b := rk_exact f (X ⊓ Y.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at b
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith

def meanRank (a n : ℕ) : ℝ := w.pow n fun z => exc (N.pow (Fin a)) (relations a fun j => A (z j))

variable [w.IsMean]

theorem meanRank_le (h : n ≤ a * Λ) (p : 0 < a) : meanRank w N A a n ≤ a * w.hull Λ N A := by
  rw [← div_le_iff₀' (by positivity)]
  refine w.le_hull fun J => (div_le_iff₀' (by positivity)).2 ?_
  calc _ ≤ w.pow n fun z => a * exc N J + ∑ j, exc J (A (z j)) := Weight.mono _ fun z => ?_
    _ = a * exc N J + n * w.share A J := by simp [w.pow_eval fun z => exc J (A z), Weight.share]
    _ ≤ _ := by nlinarith [w.share_nonneg A J]
  refine (excess_triangle₄ _ (J.pow _) _).trans (add_le_add (by simp [excess_pow]) ?_)
  rw [relations, excess_comap₄, ← excess_pi₂]
  refine excess_mono₃ ?_ le_rfl
  rintro _ ⟨x, m, rfl⟩
  exact mem_pi.2 fun j => map_ev_le J j.1 ⟨x, m, rfl⟩

variable [IsAddTorsionFree K.M]

theorem mem_of_zsmul {X : K.Sub Unit} {c : ℤ} {x} (n : c ≠ 0) (h : c • x ∈ X) : x ∈ X := by
  let f : Mat Unit Unit := .of (fun x => c • x) (by intros; simp)
  have : (ker f : K.Sub Unit) = ⊥ := by ext; simp [f, n]
  have e := rk_exact f (X.comap f)
  have l := rk_mono (map_le_iff.2 (le_refl (X.comap f)))
  rw [this, inf_bot_eq, rk_bot] at e
  rw [eq_of_le_of_rk_le (a := X) (b := X.comap f) (fun x m => by simpa [f] using zsmul_mem m c) (by linarith)]
  simpa [f] using h

theorem meanRank_step (a n) : (Λ - 1) * meanRank w N A (a + 1) n + meanRank w N A a n + w.hull Λ N A ≤ Λ * meanRank w N A (a + 1) (n + 1) := by
  suffices ∀ z : Fin n → P, (Λ - 1) * exc (N.pow _) (relations (a + 1) fun j => A (z j)) + exc (N.pow _) (relations a fun j => A (z j)) + w.hull Λ N A ≤
      Λ * w fun y => exc (N.pow _) ((relations (a + 1) fun j => A (z j)) ⊓ (A y).comap (ev _ n)) by
    simpa [meanRank, w.pow_succ_apply', relations_snoc] using (w.pow n).mono this
  intro z
  set X := N.pow _ ⊓ relations (a + 1) fun j => A (z j)
  have e (y) : exc (N.pow _) ((relations (a + 1) fun j => A (z j)) ⊓ (A y).comap (ev _ n)) = (a + 1) * rk N - rk X + exc (X.map (ev _ n)) (A y) := by
    rw [← excess_comap₄, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc]; simp [X]
  have l : X ⊓ ker (ev _ n) ≤ (N.pow _ ⊓ relations a fun j => A (z j)).map (mul a n) := by
    rintro x ⟨⟨m, r⟩, o⟩
    obtain ⟨q, m', e⟩ := exists_quotient (N.group.comap (Pi.constAddMonoidHom Unit K.M)) n x (Lin.Sub.mem_pow.1 m)
    have o : ∑ i, (n : ℤ) ^ i.1 • x i = 0 := by simpa [ev] using congrFun (mem_bot.1 (mem_comap.1 o)) ()
    obtain rfl : (mul a n).app q = x := by rw [o] at e; ext i; simpa [mul] using e i
    exact ⟨q, ⟨Lin.Sub.mem_pow.2 m', mem_relations.2 fun j => mem_of_zsmul (by omega) (ev_mul j.1 n q ▸ mem_relations.1 r j)⟩, rfl⟩
  have l := (rk_mono l).trans (rk_map_le ..)
  have h := w.hull_le Λ N A (X.map (ev _ n))
  rw [excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 ((map_mono _ inf_le_left).trans (map_ev_le N _))] at h
  simp only [e, Weight.map_add, ← Weight.share_def]
  simp only [excess_eq_rank_sub_rank_inf₂, Weight.const, Weight.IsMean.mass_eq, rk_pow, Nat.card_fin, Nat.cast_succ]
  linarith [rk_exact (ev _ n) X]

theorem le_meanRank (l : 1 ≤ Λ) {b : ℝ} (p : 0 < b) (a n : ℕ) :
    w.hull Λ N A * (n / Λ - ((n / Λ - a + b) ^ 2 + n / Λ) / (4 * b)) ≤ meanRank w N A a n := by
  have h : 0 ≤ w.hull Λ N A := w.hull_nonneg N A
  have z (a n) : 0 ≤ meanRank w N A a n := Weight.nonneg _ fun _ => exc_nonneg ..
  have l0 : 0 < Λ := by positivity
  induction n generalizing a with
  | zero => exact (z ..).trans' (mul_nonpos_of_nonneg_of_nonpos h (by simp; positivity))
  | succ n ih =>
    obtain _ | a := a
    · refine (z ..).trans' (mul_nonpos_of_nonneg_of_nonpos h ?_)
      rw [sub_nonpos, le_div_iff₀ (by positivity), Nat.cast_zero]
      nlinarith [sq_nonneg ((n + 1 : ℕ) / Λ - b), show 0 ≤ (n + 1 : ℕ) / Λ by positivity]
    · refine le_of_mul_le_mul_left ((meanRank_step w N A a n).trans' ?_) l0
      grw [← ih, ← ih]
      · refine (le_add_of_nonneg_right (b := w.hull Λ N A / (4 * b * Λ)) (by positivity)).trans_eq ?_
        push_cast; field_simp; ring
      · linarith

theorem exists_meanRank (l : 1 ≤ Λ) {ε : ℝ} (e : 0 < ε) : ∃ a n : ℕ, 0 < a ∧ n ≤ a * Λ ∧
    ∀ (K : Lin) [Ranked K] [IsAddTorsionFree K.M] (P : Type) (w : Weight P) [w.IsMean] (N : K.Sub Unit) A, a * (w.hull Λ N A - ε) ≤ meanRank w N A a n := by
  obtain ⟨b, hb⟩ := exists_nat_gt (2 / ε)
  have p : (0 : ℝ) < b := hb.trans' (by positivity)
  have b1 : (1 : ℝ) ≤ b := mod_cast (Nat.cast_pos.1 p)
  have l0 : 0 < Λ := by positivity
  have lo := Nat.floor_le (a := (b ^ 2 : ℕ) * Λ) (by positivity)
  have hi := Nat.lt_floor_add_one ((b ^ 2 : ℕ) * Λ)
  generalize ⌊(b ^ 2 : ℕ) * Λ⌋₊ = n at lo hi
  refine ⟨b ^ 2, n, pow_pos (mod_cast p) 2, lo, fun K _ _ P w _ N A => (le_meanRank w N A l p _ _).trans' ?_⟩
  have h : 0 ≤ w.hull Λ N A := w.hull_nonneg N A
  have h1 := (w.hull_le_rk Λ N A).trans (rk_le_one N)
  push_cast at *
  rw [div_lt_iff₀ e] at hb
  have lo := (div_le_iff₀ l0).2 lo
  have hi : (b : ℝ) ^ 2 - 1 ≤ n / Λ := by rw [le_div_iff₀ l0]; linarith
  have : ((n / Λ - b ^ 2 + b) ^ 2 + n / Λ) / (4 * b) ≤ b := by rw [div_le_iff₀ (by positivity)]; nlinarith
  grw [this, ← hi]; nlinarith

end RankTwoForms.Mass
