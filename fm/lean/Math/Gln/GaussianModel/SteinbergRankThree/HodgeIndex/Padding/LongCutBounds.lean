import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.SimpleCuts

noncomputable section

namespace SteinbergRankThree.Hodge.Pads
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass
open Riemann (plain plain_sys rank_plain)

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {W X Y Z K S S' T : Sys Ω} {N N' A M B C : Ω.Sub Unit} {U R : Set Site} {e e' Λ : ℝ} {m : ℕ}

def Step (k : SubField Ω) (W : Sys Ω) (e : ℝ) (X S : Sys Ω) : Prop := ∃ (U : Set Site) (N A M B C : _), (On U N ∧ On U A ∧ On Uᶜ M ∧ On Uᶜ B) ∧
  k C ∧ C ≤ N ⊓ M ∧ exc C (A ⊔ B) ≤ e ∧ sys N A = X ∧ sys M B = W ∧ sys C A = S

theorem source_plain (w : k W.source) : k (plain W).source := Sys.source_mem_sys.2 w

theorem source_pow (w : k W.source) : ∀ m : ℕ, k (W ^ m).source
  | 0 => by simpa using (Sys.Over.one (k := k) (F := k)).source
  | m + 1 => by simpa only [pow_succ] using Sys.source_mem_mul (source_pow w m) w

namespace Step
variable (h : Step k W e X S)
include h

theorem mono (l : e ≤ e') : Step k W e' X S :=
  let ⟨U, N, A, M, B, C, o, c, i, s, h⟩ := h
  ⟨U, N, A, M, B, C, o, c, i, s.trans l, h⟩

theorem isSub : S.IsSub k (X * plain W) := by
  obtain ⟨U, N, A, M, B, C, ⟨n, a, m, b⟩, c, l, -, rfl, rfl, rfl⟩ := h
  rw [plain_sys, sys_mul n a m (Class.bot _), sup_bot_eq]
  exact Sys.isSub_sys c l A

theorem realise (n : On U N) (a : On U A) (m : On Uᶜ M) (b : On Uᶜ B) (x : X = sys N A) (w : W = sys M B) :
    ∃ C, k C ∧ C ≤ N ⊓ M ∧ exc C (A ⊔ B) ≤ e ∧ sys C A = S := by
  obtain ⟨U', N', A', M', B', C, ⟨n', a', m', b'⟩, c, l, s, rfl, rfl, rfl⟩ := h
  obtain ⟨T, u, n₁, a₁⟩ := Sys.exists_sites N' A'
  obtain ⟨T', u', m₁, b₁⟩ := Sys.exists_sites M' B'
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 x
  obtain ⟨g', rfl, rfl⟩ := sys_eq_iff.1 w
  rw [on_perm] at n a m b
  obtain ⟨v, p, q⟩ := Site.exists_glue₂ (S := T ∩ U' ∩ g ⁻¹' U) (T := T' ∩ U'ᶜ ∩ g' ⁻¹' Uᶜ) (u.mono fun _ h => h.1.1) (u'.mono fun _ h => h.1.1) g g'
    (Set.disjoint_left.2 fun _ h h' => h'.1.2 h.1.2)
    ((disjoint_compl_right (a := U)).mono (Set.image_subset_iff.2 Set.inter_subset_right) (Set.image_subset_iff.2 Set.inter_subset_right))
  rw [← On.congr (On.inter (On.inter n₁ n') n) p, ← On.congr (On.inter (On.inter m₁ m') m) q, ← Hom.map_inf,
    ← On.congr (On.inter (On.inter a₁ a') a) p, ← On.congr (On.inter (On.inter b₁ b') b) q, ← Hom.map_sup]
  exact ⟨perm v C, k.perm_mem v c, (perm v).le_iff.2 l, by rwa [Emb.excess_hom_eq], sys_perm ..⟩

theorem left (s : X.IsSub k Y) : Step k W e Y S := by
  obtain ⟨N', N, A, -, l, rfl, rfl⟩ := s
  obtain ⟨M, B, U, n, a, n', -, m, b, rfl⟩ := W.exists_apart₄ N A N' A
  obtain ⟨C, c, i, s, rfl⟩ := h.realise n' a m b rfl rfl
  exact ⟨U, N, A, M, B, C, ⟨n, a, m, b⟩, c, i.trans (inf_le_inf_right M l), s, rfl, rfl, rfl⟩

theorem mul (y : k Y.source) : Step k W (e * Y.rank) (X * Y) (S * Y) := by
  obtain ⟨T, N, A, M, B, C, ⟨n, a, m, b⟩, c, l, s, rfl, rfl, rfl⟩ := h
  obtain ⟨P, D, U, -, o, p, d, rfl⟩ := Y.exists_apart ![N, A, M, B, C]
  obtain ⟨n', a', m', b', c'⟩ : On U N ∧ On U A ∧ On U M ∧ On U B ∧ On U C := ⟨o 0, o 1, o 2, o 3, o 4⟩
  refine ⟨T ∪ Uᶜ, N ⊓ P, A ⊔ D, M, B, C ⊓ P, ⟨Class.inf _ (On.inl n) (On.inr p), Class.sup _ (On.inl a) (On.inr d), by simpa using On.inter m m',
    by simpa using On.inter b b'⟩, k.inf c (Sys.source_mem_sys.1 y), inf_right_comm N M P ▸ inf_le_inf_right P l, ?_, (sys_mul n' a' p d).symm, rfl,
    (sys_mul c' a' p d).symm⟩
  rw [sup_right_comm, excess_inf_sup_of_on_compl₂ c' (Class.sup _ a' b') p d, Sys.rank_sys]
  exact mul_le_mul_of_nonneg_right s (exc_nonneg ..)

theorem sup (h' : Step k W e' X S') : ∃ R, Step k W (e + e') X R ∧ S.IsSub k R ∧ S'.IsSub k R := by
  obtain ⟨U, N, A, M, B, C, ⟨n, a, m, b⟩, c, l, s, rfl, rfl, rfl⟩ := h
  obtain ⟨D, d, l', s', rfl⟩ := h'.realise n a m b rfl rfl
  exact ⟨_, ⟨U, N, A, M, B, C ⊔ D, ⟨n, a, m, b⟩, k.sup c d, sup_le l l', by linarith [excess_sup_le₂ C D (A ⊔ B)], rfl, rfl, rfl⟩,
    Sys.isSub_sys c le_sup_left A, Sys.isSub_sys d le_sup_right A⟩

theorem rawHull_add_le_size_mul [Complete Ω] (r : k.Rich) (x : k X.source) (w : k W.source) (y : k Y.source) (p : 0 ≤ Λ) :
    (S * Y).raw k Λ + (X * (Y * W)).raw k Λ ≤ W.size * (X * Y).raw k Λ + Λ * (e * Y.rank) := by
  have := Sys.unnormalizedHull_mul_const r (Sys.source_mem_mul x y) (source_plain w) (Sys.kernel_mem_sys.2 (Class.bot _)) p
  rw [mul_right_comm, rank_plain] at this
  rw [mul_comm Y, ← mul_assoc]
  obtain ⟨U, N, A, M, B, C, ⟨n, a, m, b⟩, c, l, s, rfl, rfl, rfl⟩ := h
  rw [plain_sys, sys_mul n a m (Class.bot _), sup_bot_eq] at this
  rw [sys_mul n a m b]
  linarith [Sys.mul_le_quot_add p (k.inf (Sys.source_mem_sys.1 x) (Sys.source_mem_sys.1 w)) y (A ⊔ B) C, Sys.mul_add_quot c p l A Y,
    Sys.unnormalizedHull_mul_mono (k := k) p (le_refl (N ⊓ M)) (sup_le_sup_right (le_sup_left (a := A) (b := B)) C) Y,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s Y.rank_nonneg) p]

end Step

def Long (k : SubField Ω) (W : Sys Ω) : ℕ → ℝ → Sys Ω → Sys Ω → Prop
  | 0, _, X, S => S.IsSub k X
  | m + 1, e, X, S => ∃ T, Step k W (W.rank * e) X T ∧ Long k W m (W.rank * e) T S

theorem exists_zero (k : SubField Ω) (W : Sys Ω) (m : ℕ) (X : Sys Ω) : ∃ S : Sys Ω, S.rank = 0 ∧ Long k W m 0 X S := by
  induction m generalizing X with obtain ⟨N, A, M, B, U, -, n, a, o, b, rfl, w⟩ := X.exists_pair W
  | zero => exact ⟨sys ⊥ A, by simp, Sys.isSub_sys (Class.bot _) bot_le A⟩
  | succ m ih =>
    exact (ih (sys ⊥ A)).imp fun S h => ⟨h.1, _, ⟨U, N, A, M, B, ⊥, ⟨n, a, o, b⟩, Class.bot _, bot_le, by simp [exc], rfl, w, rfl⟩, by simpa using h.2⟩

namespace Long

theorem source (h : Long k W m e X S) : k S.source := by
  induction m generalizing e X with
  | zero => exact Sys.IsSub.source h
  | succ m ih => exact ih h.choose_spec.2

theorem mono (h : Long k W m e X S) (l : e ≤ e') : Long k W m e' X S := by
  induction m generalizing e e' X with
  | zero => exact h
  | succ m ih => have l := mul_le_mul_of_nonneg_left l W.rank_nonneg; exact Exists.imp (fun _ h => ⟨h.1.mono l, ih h.2 l⟩) h

theorem left (h : Long k W m e X S) (s : X.IsSub k Y) : Long k W m e Y S := by
  cases m
  exacts [Sys.IsSub.trans h s, Exists.imp (fun _ h => ⟨h.1.left s, h.2⟩) h]

theorem trans {n : ℕ} (h : Long k W m e X S) (h' : Long k W n (W.rank ^ m * e) S T) : Long k W (n + m) e X T := by
  induction m generalizing e X with
  | zero => simpa using h'.left h
  | succ m ih => exact Exists.imp (fun _ h => ⟨h.1, ih h.2 (by rwa [← mul_assoc, ← pow_succ])⟩) h

theorem right (h : Long k W m e X S) (s : T.IsSub k S) : Long k W m e X T := by simpa using h.trans (n := 0) s

theorem isSub (h : Long k W m e X S) (w : k W.source) : S.IsSub k (X * plain W ^ m) := by
  induction m generalizing e X with
  | zero => simpa [Long] using h
  | succ m ih =>
    obtain ⟨T, s, h⟩ := h
    simpa only [pow_succ', mul_assoc] using (ih h).trans (s.isSub.mul_right (source_pow (source_plain w) m))

theorem mul (h : Long k W m e X S) (y : k Y.source) : Long k W m (e * Y.rank) (X * Y) (S * Y) := by
  induction m generalizing e X with
  | zero => exact Sys.IsSub.mul_right h y
  | succ m ih => obtain ⟨T, s, h⟩ := h; exact ⟨T * Y, mul_assoc _ e _ ▸ ⟨s.mul y, ih h⟩⟩

theorem sup (h : Long k W m e X S) (h' : Long k W m e' X S') : ∃ R, Long k W m (e + e') X R ∧ S.IsSub k R ∧ S'.IsSub k R := by
  induction m generalizing e e' X with
  | zero =>
    obtain ⟨C, N, A, c, l, rfl, rfl⟩ := h
    obtain ⟨D, d, l', rfl⟩ := Sys.isSub_sys_iff.1 h'
    exact ⟨_, Sys.isSub_sys (k.sup c d) (sup_le l l') A, Sys.isSub_sys c le_sup_left A, Sys.isSub_sys d le_sup_right A⟩
  | succ m ih =>
    obtain ⟨⟨_, s, h⟩, _, s', h'⟩ := And.intro h h'
    obtain ⟨T, t, a, b⟩ := s.sup s'
    exact (ih (h.left a) (h'.left b)).imp fun R r => ⟨⟨T, (mul_add _ e e').symm ▸ ⟨t, r.1⟩⟩, r.2⟩

private theorem words' (u : U.Countable) (n : On U N) (n' : On U N') (a : On U A) (o : On Uᶜ M) (b : On Uᶜ B) (kn : k N) (l : C ≤ N')
    (h : Long k W m e (sys M B) T) (h' : Long k W m e' (sys C (A ⊔ B)) Z) :
    ∃ R : Sys Ω, Long k W m (exc N A * e + e') (sys (N ⊓ M ⊔ C) (A ⊔ B)) R ∧ Z.rank + exc N (A ⊔ N') * T.rank ≤ R.rank := by
  induction m generalizing e e' M C with
  | zero =>
    obtain ⟨M', km, o', i, rfl⟩ : ∃ M', k M' ∧ On Uᶜ M' ∧ M' ≤ M ∧ sys M' B = T := by
      obtain ⟨M', km, i, rfl⟩ := Sys.isSub_sys_iff.1 h
      obtain ⟨g, f, o'⟩ := exists_perm_off_family u (X := ![M, B]) (by simp [Fin.forall_fin_succ, o, b]) fun _ : Unit => M'
      obtain ⟨f, f'⟩ : perm g M = M ∧ perm g B = B := ⟨f 0, f 1⟩
      exact ⟨_, k.perm_mem g km, o' (), ((perm g).mono i).trans f.le, by simpa only [f'] using sys_perm g M' B⟩
    obtain ⟨C', kc, j, rfl⟩ := Sys.isSub_sys_iff.1 h'
    refine ⟨_, Sys.isSub_sys (k.sup (k.inf kn km) kc) (by gcongr) _, ?_⟩
    simp only [Sys.rank_sys]
    grw [Hulls.excess_sup_eq_add₅, ← excess_inf_sup_of_on_compl₂ n (Class.sup _ a n') o' b, sup_right_comm, ← j.trans l]
  | succ m ih =>
    obtain ⟨⟨T₁, s, h⟩, Z₁, s', h'⟩ := And.intro h h'
    obtain ⟨U₁, u₁, o₁, b₁⟩ := Sys.exists_sites M B
    obtain ⟨U₂, u₂, c, -⟩ := Sys.exists_sites C C
    obtain ⟨P, D, R, -, d, p, q, rfl⟩ := W.exists_off ((u.union u₁).union u₂)
    obtain ⟨M', km, o', i, v, rfl⟩ : ∃ M', k M' ∧ On Uᶜ M' ∧ M' ≤ M ⊓ P ∧ exc M' (B ⊔ D) ≤ (sys P D).rank * e ∧ sys M' B = T₁ := by
      obtain ⟨M', km, i, v, rfl⟩ := s.realise (U := Rᶜ) (N := M) (A := B) (M := P) (B := D) (by sites) (by sites) (by simpa) (by simpa) rfl rfl
      obtain ⟨g, f, o'⟩ := exists_perm_off_family u (X := ![M ⊓ P, B, B ⊔ D])
        (by simp only [Fin.forall_fin_succ]; exact ⟨show On _ (M ⊓ P) by sites, b, show On _ (B ⊔ D) by sites, nofun⟩) fun _ : Unit => M'
      obtain ⟨f, f₁, f₂⟩ : perm g (M ⊓ P) = M ⊓ P ∧ perm g B = B ∧ perm g (B ⊔ D) = B ⊔ D := ⟨f 0, f 1, f 2⟩
      exact ⟨_, k.perm_mem g km, o' (), ((perm g).mono i).trans f.le, by rwa [← f₂, Emb.excess_hom_eq], by simpa only [f₁] using sys_perm g M' B⟩
    obtain ⟨C', kc, j, v', rfl⟩ := s'.realise (U := Rᶜ) (N := C) (A := A ⊔ B) (M := P) (B := D) (by sites) (by sites) (by simpa) (by simpa) rfl rfl
    refine (ih o' ((j.trans inf_le_left).trans l) h h').imp fun _ r => ⟨⟨_, ⟨Rᶜ, N ⊓ M ⊔ C, A ⊔ B, P, D, N ⊓ M' ⊔ C', ⟨by sites, by sites, by simpa, by simpa⟩,
      k.sup (k.inf kn km) kc, ?_, ?_, rfl, rfl, rfl⟩, r.1.mono (by linarith)⟩, r.2⟩
    · grw [i, j, ← inf_assoc]; exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
    · have := exc_nonneg N A
      grw [excess_sup_le₂, v', sup_assoc, excess_inf_sup_of_on_compl₂ n a o' (by sites), v]
      linarith

theorem words (s : K.IsSub k S) (x : k S.source) (y : k Y.source) (h : Long k W m e Y T) (h' : Long k W m e' (K * Y) Z) :
    ∃ R : Sys Ω, Long k W m (S.rank * e + e') (S * Y) R ∧ Z.rank + (S.rank - K.rank) * T.rank ≤ R.rank := by
  obtain ⟨C, N, A, -, l, rfl, rfl⟩ := s
  obtain ⟨M, B, U, u, o, p, b, rfl⟩ := Y.exists_apart ![N, C, A]
  obtain ⟨n, c, a⟩ : On U N ∧ On U C ∧ On U A := ⟨o 0, o 1, o 2⟩
  rw [sys_mul c a p b] at h'
  simpa only [sys_mul n a p b, Sys.rank_sys, Hulls.exc_sup_eq_sub_of_le l, sup_eq_left.2 (inf_le_inf_right M l)] using
    words' u n c a p b (Sys.source_mem_sys.1 x) inf_le_left h h'

variable [Complete Ω] (h : Long k W m e X S) (r : k.Rich) (x : k X.source) (w : k W.source) (two : W.size = 2 * W.rank) (y : k Y.source) (p : 0 ≤ Λ)
include h r x w two y p

theorem rawHull_le_rank_pow_mul : (S * Y).raw k Λ ≤ W.rank ^ m * ((X * Y).raw k Λ + m * (Λ * (e * Y.rank))) := by
  induction m generalizing e X with
  | zero => simpa using (Sys.IsSub.mul_right h y).raw_le_raw p
  | succ m ih =>
    obtain ⟨T, s, h⟩ := h
    have a := s.rawHull_add_le_size_mul r x w y p
    have b := Sys.unnormalizedHull_le_mul r (Sys.source_mem_mul x y) w p
    rw [two, ← mul_assoc X] at a
    have := W.rank_nonneg
    push_cast
    linear_combination ih h s.isSub.source + W.rank ^ m * (a + b)

theorem raw_mul_pow_le_chernoff {a b : ℝ} (a1 : 1 ≤ a) (b0 : 0 ≤ b) (mean : a + b = 2 * (a * b)) (e0 : 0 ≤ e) (d : ℕ) : (S * (Y * W ^ d)).raw k Λ ≤
    W.rank ^ (m + d) * ((X * Y).raw k Λ + (m + d) * (Λ * (e * Y.rank))) + a ^ d * b ^ m * (Λ * (S * (Y * W ^ d)).rank) := by
  have w0 := W.rank_nonneg
  have s0 (Z : Sys Ω) := mul_nonneg p Z.rank_nonneg
  induction m generalizing e X Y d with
  | zero =>
    have := Y.rank_nonneg
    have := Sys.unnormalised_nonneg (X := X * Y) (k := k) p
    exact (Sys.raw_le_mul_rank (Sys.source_mem_mul h.source (Sys.source_mem_mul y (source_pow w d))) p).trans
      (le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_left (s0 _) (by simpa using one_le_pow₀ a1)))
  | succ m ih =>
    induction d generalizing Y with
    | zero => exact le_add_of_le_of_nonneg (by simpa using h.rawHull_le_rank_pow_mul r x w two y p) (mul_nonneg (by positivity) (s0 _))
    | succ d ih' =>
      obtain ⟨T, s, h⟩ := h
      have f := ih h s.isSub.source y (by positivity) (d + 1)
      have g := ih' (Sys.source_mem_mul y w)
      have c := s.rawHull_add_le_size_mul r x w y p
      rw [two] at c
      rw [mul_assoc Y, ← pow_succ', Sys.rank_mul Y W] at g
      have := Y.rank_nonneg
      have z : 0 ≤ W.rank ^ (m + d + 2) * (Λ * (e * Y.rank)) := by positivity
      push_cast at f g ⊢
      linear_combination (f + g + W.rank ^ (m + d + 1) * c + z + a ^ d * b ^ m * (Λ * (S * (Y * W ^ (d + 1))).rank) * mean) / 2

end Long
end SteinbergRankThree.Hodge.Pads
