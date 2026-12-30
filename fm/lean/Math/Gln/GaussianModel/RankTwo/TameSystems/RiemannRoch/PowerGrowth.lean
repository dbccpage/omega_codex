import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Main

namespace Maass.Varieties.Rate
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sys

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {N M P Q R X Y Z : Sys Ω} {t z ε Λ : ℝ}

theorem exists_common (x : X.IsSub k Z) (y : Y.IsSub k Z) : ∃ C : Sys Ω, C.IsSub k X ∧ C.IsSub k Y ∧ Y.size - C.size ≤ Z.size - X.size := by
  obtain ⟨X, N, A, kx, x, rfl, rfl⟩ := x
  obtain ⟨Y, ky, le, rfl⟩ := isSub_sys_iff.1 y
  refine ⟨sys (X ⊓ Y) A, isSub_sys (k.inf kx ky) inf_le_left A, isSub_sys (k.inf kx ky) inf_le_right A, ?_⟩
  simp only [size_sys]
  linarith [rk_sup_add_inf X Y, rk_mono (sup_le x le)]

variable [Complete Ω]

theorem exists_ratio (r : k.Rich) (y : k Y.source) (n : k N.source) (l : 0 ≤ Λ) (t : ℝ) : ∃ (X : Sys Ω) (z : ℝ), X.IsSub k Y ∧ Petridis.Tame k N z t X ∧
    Λ * z ≤ 2 * ((Y * N).raw k Λ - (Y * N).raw k (Λ / 2)) ∧ t * (Y.size - X.size) + (X * N).raw k Λ ≤ (Y * N).raw k Λ := by
  obtain ⟨Y, A, rfl⟩ := Y.exists_rep
  obtain ⟨S, s, oY, oA⟩ := Sys.exists_sites Y A
  obtain ⟨P, B, U, u, d, oP, oB, rfl⟩ := N.exists_off s
  rw [source_mem_sys] at y n
  have j := isMinimiser (k.inf y n) l (A ⊔ B)
  have oJ : On (S ∪ U) (minimiser k Λ (Y ⊓ P) (A ⊔ B)) :=
    on_minimiser l (Class.inf _ (On.inl oY) (On.inr oP)) (Class.sup _ (On.inl oA) (On.inr oB))
  obtain ⟨X, oX, h⟩ := Petridis.exists_best k s u oY oP oJ t
  refine ⟨sys X A, _, isSub_sys h.1.1 h.1.2.2 A, Petridis.tame_of_best r s u d oA oP oB oJ n j.mem oX h, ?_, ?_⟩ <;>
    simp only [sys_mul_of_disjoint d oY oA oP oB, sys_mul_of_disjoint d oX oA oP oB, raw_sys_eq_unnormalisedHull, size_sys]
  · exact Fractions.share_le j
  · have := h.le ⟨y, On.compl oY d.symm, le_rfl⟩
    simp only [Petridis.scaledRankSubExcess] at this
    linarith [j.eq, rawHull_le (N := X ⊓ P) (A := A ⊔ B) l j.mem]

theorem raw_sq_le_mul_rank_add (r : k.Rich) (sw : k.Swaps F) (h : Petridis.Tame k N z t X) (x : k X.source) (n : N.Over k F) (l : 0 ≤ Λ) (t0 : 0 ≤ t) :
    (X * N * N).raw k Λ ≤ ((X * N).raw k Λ + Λ * z + 2 * ((X * N).raw k Λ - (X * N).raw k (Λ / 2))) * N.rank +
      t * ((X * N).raw k Λ - X.raw k Λ * N.rank) := by
  obtain ⟨P, B, rfl⟩ := N.exists_rep
  have ⟨kP, fB, _⟩ := over_sys.1 n
  obtain ⟨G, kG, le, rG, eG, -⟩ := Fractions.exists_exact r kP (A := B) (le_baseConstants_of_swaps sw fB) k.bot bot_le
  obtain ⟨X, A, S, oP, oB, oG, -, oX, oA, rfl⟩ := X.exists_apart₄ P B G G
  have kX := source_mem_sys.1 x
  have e : sys X A * sys P B = sys (P ⊓ X) (B ⊔ A) := by rw [mul_comm, sys_mul oP oB oX oA]
  obtain ⟨J, j⟩ : ∃ J, IsMinimiser k Λ (P ⊓ X) (B ⊔ A) J := ⟨_, isMinimiser (k.inf kP kX) l _⟩
  have sub : G ⊓ X ⊔ J ≤ P ⊓ X := sup_le (inf_le_inf_right _ le) j.le
  have kZ : k (G ⊓ X ⊔ J) := Class.sup _ (k.inf kG kX) j.mem
  have a := h _ (sys (G ⊓ X ⊔ J) (B ⊔ A)) n.top (e ▸ isSub_sys kZ sub _) Λ l
  have b : (sys (G ⊓ X ⊔ J) (B ⊔ A) * sys P B).raw k Λ ≤ (sys (G ⊓ X) (B ⊔ A) * sys P B).raw k Λ + (sys J (B ⊔ A) * sys P B).raw k Λ := by
    obtain ⟨P', B', U, o₁, o₂, o₃, -, p, q, f⟩ := (sys P B).exists_apart₄ (G ⊓ X) J (B ⊔ A) J
    rw [← f, sys_mul (Class.sup _ o₁ o₂) o₃ p q, sys_mul o₁ o₃ p q, sys_mul o₂ o₃ p q, (On.indep_compl o₁ p).sup_inf (On.indep_compl o₂ p)]
    simpa only [raw_sys_eq_unnormalisedHull] using unnormalisedHull_sup_le l _ _ _
  have c : (sys (G ⊓ X) (B ⊔ A) * sys P B).raw k Λ ≤ (sys X A * sys P B).raw k Λ * exc P B := by
    rw [← sys_mul oG oB oX oA, mul_assoc]
    refine (unnormalizedHull_mul_mono l le_rfl bot_le _).trans ?_
    rw [mul_comm, unnormalizedHull_mul_const r (source_mem_mul x n.1) (by simpa) (by simp) l]
    simp [rG]
  have d := raw_le_mul_rank (X := sys J (B ⊔ A) * sys P B) (source_mem_mul (source_mem_sys.2 j.mem) n.1) l
  have f := (le_unnormalisedHull_inf_sup r l kX kG oX oA (by rwa [compl_compl]) (by rwa [compl_compl] : On Sᶜᶜ B)).trans (rawHull_le l j.mem)
  rw [eG, inf_comm X, sup_comm A] at f
  have g := mul_le_mul_of_nonneg_right (Fractions.share_le j) (exc_nonneg P B)
  have i : rk (P ⊓ X) - rk (G ⊓ X ⊔ J) ≤ rawHull k Λ (P ⊓ X) (B ⊔ A) - rawHull k Λ X A * exc P B := by
    have := j.eq
    rw [exc, sup_eq_left.2 j.le] at this
    rw [exc.eq_1 (G ⊓ X)] at f
    linarith
  rw [rank_mul_hull (source_mem_mul (source_mem_mul x n.1) n.1) l, rank_mul_hull (source_mem_mul (source_mem_sys.2 kZ) n.1) l] at a
  simp only [e, raw_sys_eq_unnormalisedHull, size_sys, rank_sys, rank_mul, Fractions.unnormalizedTail] at a c d g ⊢
  linarith [mul_le_mul_of_nonneg_left i t0]

theorem tame_mul (h : Petridis.Tame k N z t X) (m : M.Over k ⊤) : Petridis.Tame k N (z * M.rank) t (X * M) := fun M' Y o s Λ l => by
  simpa only [mul_assoc, rank_mul] using h (M * M') Y (m.mul o) (by rwa [← mul_assoc]) Λ l

theorem tail_le_of_sub (s : X.IsSub k Y) (y : k Y.source) (n : N.Over k F) (l : 0 ≤ Λ) :
    X.rank * Fractions.tail k (X * N) Λ ≤ Y.rank * Fractions.tail k (Y * N) Λ := by
  have l' : 0 ≤ Λ / 2 := by positivity
  have := (s.mul_right n.1).unnormalisedHull_sub_le (source_mem_mul y n.1) l' (half_le_self l)
  simp only [← rank_mul_hull (source_mem_mul y n.1), ← rank_mul_hull (source_mem_mul s.source n.1), l, l', rank_mul] at this
  exact le_of_mul_le_mul_left (by simp only [Fractions.tail]; linarith) n.pos

theorem exists_power {m : ℕ} {γ δ : ℝ} (r : k.Rich) (sw : k.Swaps F) (y : k Y.source) (n : N.Over k F) (l : 0 ≤ Λ) (e : 0 ≤ ε) (d0 : 0 ≤ δ)
    (d : ∀ i < m, Y.rank * Fractions.tail k (Y * N ^ (i + 1)) Λ ≤ δ) (g : Y.rank * ((Y * N).hull k Λ - Y.hull k Λ) + 2 * m * δ ≤ γ) :
    ∃ X : Sys Ω, X.IsSub k Y ∧ ε * (Y.size - X.size) ≤ γ ∧ X.rank * ((X * N ^ m).hull k Λ - X.hull k Λ) ≤ m * ((1 + ε) ^ m * γ) := by
  have p := n.pos
  obtain ⟨X, z, s, h, a, b⟩ := exists_ratio r y n.1 l ((1 + ε) * N.rank)
  have f := s.unnormalizedHull_le_add l
  have up := mul_le_mul_of_nonneg_left (hull_le_mul r s.source n l) X.rank_nonneg
  have l' : 0 ≤ Λ / 2 := by positivity
  simp only [← rank_mul_hull (source_mem_mul s.source n.1) l, ← rank_mul_hull s.source l, ← rank_mul_hull (source_mem_mul y n.1), ← rank_mul_hull y l,
    l, l', rank_mul] at a b f
  replace b : (1 + ε) * (Y.size - X.size) + X.rank * (X * N).hull k Λ ≤ Y.rank * (Y * N).hull k Λ := le_of_mul_le_mul_left (by linarith) p
  have c0 := mul_nonneg e (sub_nonneg.2 s.size_le)
  have md : 0 ≤ m * δ := by positivity
  have g0 : 0 ≤ γ := by linarith
  have step (i : ℕ) (lt : i < m) : X.rank * ((X * N ^ (i + 1)).hull k Λ - (X * N ^ i).hull k Λ) ≤ (1 + ε) ^ i * (γ - 2 * (m - i) * δ) := by
    induction i with
    | zero => simp; linarith
    | succ i ih =>
      have k₀ := source_mem_mul s.source (n.pow i).1
      have k₁ := source_mem_mul k₀ n.1
      have c := raw_sq_le_mul_rank_add r sw (tame_mul h (n.pow i).top) k₀ n l (by positivity)
      simp only [← rank_mul_hull (source_mem_mul k₁ n.1) l, ← rank_mul_hull k₁, ← rank_mul_hull k₀ l, l, l', rank_mul] at c
      simp only [mul_assoc X, ← pow_succ] at c
      have q := mul_pos (n.pow i).pos p
      replace c : X.rank * (X * N ^ (i + 1 + 1)).hull k Λ ≤ X.rank * (X * N ^ (i + 1)).hull k Λ + Y.rank * Fractions.tail k (Y * N) Λ +
          X.rank * Fractions.tail k (X * N ^ (i + 1)) Λ + (1 + ε) * (X.rank * ((X * N ^ (i + 1)).hull k Λ - (X * N ^ i).hull k Λ)) :=
        le_of_mul_le_mul_left (by simp only [Fractions.tail]; linarith [mul_le_mul_of_nonneg_left a q.le]) (mul_pos q p)
      have t₁ := d 0 (by omega)
      rw [zero_add, pow_one] at t₁
      have t₂ := (tail_le_of_sub s y (n.pow (i + 1)) l).trans (d i (by omega))
      have t₃ := mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity : 0 ≤ 1 + ε)
      have t₄ := mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith) : 1 ≤ (1 + ε) ^ (i + 1)) d0
      rw [pow_succ (1 + ε)] at t₄ ⊢
      push_cast
      linarith
  refine ⟨X, s, by linarith, ?_⟩
  have := Finset.sum_le_card_nsmul (.range m) (fun i => X.rank * ((X * N ^ (i + 1)).hull k Λ - (X * N ^ i).hull k Λ)) ((1 + ε) ^ m * γ) fun i lt => by
    rw [Finset.mem_range] at lt
    have : (0 : ℝ) ≤ m - i := sub_nonneg.2 (mod_cast lt.le)
    calc _ ≤ _ := step i lt
      _ ≤ (1 + ε) ^ i * γ := by gcongr; exact sub_le_self _ (by positivity)
      _ ≤ _ := by gcongr; linarith
  simpa [← Finset.mul_sum, Finset.sum_range_sub fun i => (X * N ^ i).hull k Λ, -Finset.sum_sub_distrib] using this

def Linear (k : SubField Ω) (j : ℕ) (N B : Sys Ω) : Prop :=
  ∀ ⦃M : Sys Ω⦄ ⦃Λ⦄, M.Over k ⊤ → 0 ≤ Λ → (M * B).hull k Λ ≤ M.hull k Λ + j * ((M * N).hull k Λ - M.hull k Λ)

theorem exists_filled {j m : ℕ} {U γ δ θ : ℝ} {B : Sys Ω} (r : k.Rich) (sw : k.Swaps F) (h : Fractions.IsNext k θ N P Q R) (n : N.Over k F) (q : Q.Over k F)
    (o : M.Over k F) (b : B.Over k F) (lin : Linear k j (N ^ m) B) (l : 0 ≤ Λ) (e : 0 ≤ ε) (d0 : 0 ≤ δ) (d : ∀ i < m, Fractions.tail k (Q * M * N ^ (i + 1)) Λ ≤ δ)
    (u : (R * M).hull k Λ + Fractions.tail k (Q * M * N) Λ + Fractions.tail k (Q * M) Λ + θ * Λ ≤ U) (g : U - (Q * M).hull k Λ + 2 * m * δ ≤ γ) :
    ∃ X : Sys Ω, X.IsSub k (P * M) ∧ ε * ((P * M).size - X.size) ≤ (P * M).rank * γ ∧
      X.rank * (X * B).hull k Λ ≤ (P * M).rank * (U + j * (m * ((1 + ε) ^ m * γ))) := by
  obtain ⟨Y₀, Y, Y₁, A, gen, btw, e₀, e₁, hall⟩ := h.hall o.top l
  replace hall := hall.trans u
  replace o := q.mul o
  rw [← e₁] at o d g
  have p := gen.pos
  have rY := (gen.upper btw).eq
  have y := (gen.upper btw).gen.over o
  have f : (sys Y₁ A).hull k Λ ≤ (sys Y A).hull k Λ + exc Y₁ Y / exc Y₁ A := by
    rw [hull_sys, hull_sys, rY, ← add_div]; gcongr ?_ / _; exact rawHull_le_add_excess l ..
  obtain ⟨Z, s, a, w⟩ := exists_power (m := m) (γ := exc Y₁ A * γ) (δ := exc Y₁ A * δ) r sw y.1 n l e (by positivity)
    (fun i lt => (tail_le_of_sub (isSub_sys btw.mem btw.hi A) o.1 (n.pow _) l).trans (by rw [rank_sys]; grw [d i lt])) (by rw [rank_sys, rY]; nlinarith)
  obtain ⟨X, x, x', c⟩ := exists_common s (isSub_sys gen.lo btw.lo A)
  rw [← e₀, rank_sys, gen.eq]
  refine ⟨X, x', by grw [c, a], ?_⟩
  have h₁ := (x.mul_right b.1).raw_le_raw l
  have h₂ := s.raw_le_raw l
  simp only [← rank_mul_hull (source_mem_mul x.source b.1) l, ← rank_mul_hull (source_mem_mul s.source b.1) l, ← rank_mul_hull s.source l, y.raw_eq_rank_mul_hull,
    rank_mul, rank_sys, rY] at h₁ h₂
  replace h₁ : X.rank * (X * B).hull k Λ ≤ Z.rank * (Z * B).hull k Λ := le_of_mul_le_mul_left (by linarith) b.pos
  have h₃ : Z.rank * (Z * B).hull k Λ ≤ Z.rank * (Z.hull k Λ + j * ((Z * N ^ m).hull k Λ - Z.hull k Λ)) := by
    obtain z | z := Z.rank_nonneg.eq_or_lt
    exacts [by simp [← z], mul_le_mul_of_nonneg_left (lin (s.over y z).top l) z.le]
  have h₄ : (sys Y A).hull k Λ ≤ U := by linarith [hull_le_mul r y.1 n l, div_nonneg (exc_nonneg Y₁ Y) p.le]
  linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg j), mul_le_mul_of_nonneg_left h₄ p.le]

theorem exists_cut {D : ℝ} (r : k.Rich) (s : X.IsSub k Y) (n : N.Over k F) (l : 0 < Λ) (j : ℕ) (h : X.rank * (X * N).hull k Λ ≤ Y.rank * D) :
    ∃ C, Sys.IsCut k N j (j * N.rank * D / Λ) C Y ∧ X.size - C.size ≤ j * N.rank * D * Y.rank := by
  obtain ⟨X, Y, A, x, le, rfl, rfl⟩ := s
  obtain ⟨J, b, i⟩ := exists_knife (Fin j) r n.1 ![X, Y, A]
  have m (a) := isMinimiser x l.le (A ⊔ J a)
  have raw (a) : rawHull k Λ X (A ⊔ J a) ≤ N.rank * (exc Y A * D) := by
    have e : sys X (A ⊔ J a) = N.fill k * sys X A := by
      rw [← b.copy a, mul_comm, Cut.sys_mul (by have := i 0 a; have := i 2 a; simp only [Matrix.cons_val] at *; indep), inf_top_eq]
    rw [← raw_sys_eq_unnormalisedHull, ← rank_mul_hull (by simpa) l.le, e, ((Cut.spans_fill r n.1).mul_right (by simpa)).hull_eq l.le, rank_mul, Cut.rank_fill r n.1, mul_assoc, mul_comm N]
    exact mul_le_mul_of_nonneg_left (by simpa using h) n.pos.le
  refine ⟨sys (X ⊓ Finset.univ.inf fun a => minimiser k Λ X (A ⊔ J a)) A, ⟨J, _, Y, A, b, ⟨k.inf x (Finset.inf_induction k.top (fun _ p _ q => k.inf p q)
    fun a _ => (m a).mem), inf_le_left.trans le, i 1, i 2, _, fun a => (m a).mem, fun a => inf_le_right.trans (Finset.inf_le (Finset.mem_univ a)),
    fun a c ne => indep_minimiser l.le (i 0 c) (by have := i 2 c; have := b.indep a c ne; simp only [Matrix.cons_val] at *; indep), ?_⟩, rfl, rfl⟩, ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => (le_div_iff₀' l).2 ((m a).mul_share_le.trans (raw a))).trans (le_of_eq ?_)
    simp; ring
  · have (t : Finset (Fin j)) : exc X (t.inf fun a => minimiser k Λ X (A ⊔ J a)) ≤ t.card * (N.rank * (exc Y A * D)) := by
      induction t using Finset.cons_induction with
      | empty => simp [exc]
      | cons a t _ ih =>
        have := Hulls.excess_submodular₄ X (minimiser k Λ X (A ⊔ J a)) X (t.inf fun a => minimiser k Λ X (A ⊔ J a))
        simp only [sup_idem, inf_idem] at this
        simp only [Finset.inf_cons, Finset.card_cons, Nat.cast_succ]
        linarith [(m a).corank_le_unnormalisedHull, raw a, exc_nonneg X (minimiser k Λ X (A ⊔ J a) ⊔ t.inf fun a => minimiser k Λ X (A ⊔ J a))]
    specialize this .univ
    simp only [size_sys, rank_sys, Finset.card_univ, Fintype.card_fin, exc.eq_1 X] at this ⊢
    linarith [rk_sup_add_inf X (Finset.univ.inf fun a => minimiser k Λ X (A ⊔ J a))]

end Maass.Varieties.Rate
