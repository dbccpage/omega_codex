import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.TwistExactSequence

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Matrix Set
open Fintype (card)
open scoped NNReal

variable {σ : Type} {𝔅 : Bundles σ} {F G H X A B C Z : Cx 𝔅} {w w' w'' : ℝ} {N N' N'' : ℝ≥0}

variable (𝔅) in
structure Sec (w : ℝ) (N : ℝ≥0) where
  {A B : Cx 𝔅}
  x : A ⟶ B
  source : A.Pure 0 0
  target : B.Pure (fun _ => w) 0
  [some : Nonempty B.ι]
  ratio : (card A.ι : ℝ≥0) = card B.ι * N

attribute [instance] Sec.some

namespace Sec

theorem ratio' (s : Sec 𝔅 w N) : (card s.A.ι : ℝ) = card s.B.ι * N := congrArg NNReal.toReal s.ratio

abbrev mul (s : Sec 𝔅 w N) (t : Sec 𝔅 w' N') (h : w + w' = w'') (e : N * N' = N'') : Sec 𝔅 w'' N'' where
  x := s.x ⊡ t.x
  source := s.source.tensor t.source
  target := s.target.tensor t.target (h ▸ rfl)
  ratio := by simp [s.ratio, t.ratio, ← e]; ring

abbrev one (h : 0 = w) (e : 1 = N) : Sec 𝔅 w N := ⟨𝟙 𝔅.unit, pure_unit, h ▸ pure_unit, by simpa⟩

def pow (s : Sec 𝔅 w N) : ∀ n : ℕ, Sec 𝔅 (n * w) (N ^ n)
  | 0 => one (by simp) (by simp)
  | n + 1 => (s.pow n).mul s (by simp [add_mul]) (pow_succ ..).symm

theorem pow_succ (s : Sec 𝔅 w N) (n) : s.pow (n + 1) = (s.pow n).mul s (by simp [add_mul]) (_root_.pow_succ ..).symm := rfl

end Sec

namespace Theory
variable (K : Theory 𝔅) (f : F ⟶ G) (g : G ⟶ H) (s : Sec 𝔅 w N) (t : Sec 𝔅 w' N') (h : w + w' = w'') (e : N * N' = N'')

def rank : ℝ := K.ρ (f ⊡ s.x) / card s.B.ι

def nullity : ℝ := N * K.ρ f - K.rank f s
def corank : ℝ := (K.tw 0 w).ρ f - K.rank f s
def cut : Theory 𝔅 := (card s.B.ι : ℝ≥0)⁻¹ • K.tensor (cone s.x)

@[simp] theorem cut_tensor : (K.cut s).tensor Z = (K.tensor Z).cut s := by simp [cut, K.tensor_comm Z]
@[simp] theorem tw_cut (j u) : (K.tw j u).cut s = (K.cut s).tw j u := (K.cut_tensor s).symm
@[simp] theorem smul_cut (c : ℝ≥0) : (c • K).cut s = c • K.cut s := smul_comm _ c (K.tensor _)
theorem cut_comm : (K.cut s).cut t = (K.cut t).cut s := by rw [cut, cut_tensor, ← smul_cut]; rfl

theorem tensor_source : K.tensor s.A = (card s.B.ι : ℝ≥0) • N • K := by simp [K.tensor_pure s.source, s.ratio, mul_smul]
theorem tensor_target : K.tensor s.B = (card s.B.ι : ℝ≥0) • K.tw 0 w := by simpa using K.tensor_time s.target
theorem ρ_source : K.ρ (f ⊡ 𝟙 s.A) = card s.B.ι * (N * K.ρ f) := by simp [← tensor_ρ, tensor_source]
theorem ρ_target : K.ρ (f ⊡ 𝟙 s.B) = card s.B.ι * (K.tw 0 w).ρ f := by simp [← tensor_ρ, tensor_target]
theorem ρ_sec : K.ρ (f ⊡ s.x) = card s.B.ι * K.rank f s := by simp [rank, mul_div_cancel₀]
theorem rank_tensor : K.rank (f ⊡ 𝟙 Z) s = (K.tensor Z).rank f s := by rw [rank, right_comm]; rfl
@[simp] theorem smul_rank (c : ℝ≥0) : (c • K).rank f s = c * K.rank f s := mul_div_assoc ..

theorem _root_.SteinbergForms.Round.Sec.cancel {a b : ℝ} (h : card s.B.ι * a ≤ card s.B.ι * b) : a ≤ b := le_of_mul_le_mul_left h (by positivity)

theorem tri_cut : Tri (N • K) (K.tw 0 w) (K.cut s) := by simpa [tensor_source, tensor_target, cut] using (K.tri_cone s.x).smul (card s.B.ι)⁻¹

theorem rank_nonneg : 0 ≤ K.rank f s := div_nonneg (by simp) (by simp)
theorem rank_le_source : K.rank f s ≤ N * K.ρ f := s.cancel (by simpa [ρ_sec, tensor_source] using K.le_tensor_source f s.x)
theorem rank_le_target : K.rank f s ≤ (K.tw 0 w).ρ f := s.cancel (by simpa [ρ_sec, tensor_target] using K.le_tensor_target f s.x)
theorem rank_le_left : K.rank (f ≫ g) s ≤ K.rank f s := by grw [rank, rank, le_left₁]
theorem rank_le_right : K.rank (f ≫ g) s ≤ K.rank g s := by grw [rank, rank, le_right₁]
theorem nullity_nonneg : 0 ≤ K.nullity f s := sub_nonneg.2 (rank_le_source ..)
theorem corank_nonneg : 0 ≤ K.corank f s := sub_nonneg.2 (rank_le_target ..)

theorem nullity_comp : K.nullity (f ≫ g) s ≤ K.nullity g s := s.cancel <| by
  have := K.frobenius (f ⊡ 𝟙 _) (g ⊡ 𝟙 _) (𝟙 _ ⊡ s.x); simp [ρ_sec, ρ_source] at this; unfold nullity; linarith

theorem corank_comp : K.corank (f ≫ g) s ≤ K.corank f s := s.cancel <| by
  have := K.frobenius (𝟙 _ ⊡ s.x) (f ⊡ 𝟙 _) (g ⊡ 𝟙 _); simp [ρ_sec, ρ_target] at this; unfold corank; linarith

theorem null₂ {x : A ⟶ B} (n : Null x) : K.ρ (f ⊡ x) = 0 := by simpa [K.comm f] using K.of_null (null_comp (null_tensor n F) (𝟙 _ ⊡ f))

theorem add_le₂ {x : A ⟶ B} {y : B ⟶ C} (n : Null (x ≫ y)) : K.ρ (f ⊡ x) + K.ρ (f ⊡ y) ≤ K.ρ (f ⊡ 𝟙 B) := by
  simpa [K.null₂ f n] using K.frobenius (𝟙 _ ⊡ x) (f ⊡ 𝟙 _) (𝟙 _ ⊡ y)

theorem ρ_shiftMap (n) : K.ρ (shiftMap f n) = (K.tw n 0).ρ f := by
  let p (Z : Cx 𝔅) : Like (Z ⊠ free ⟨1, 𝔅.one_mem⟩ Unit (-n)) ((Z.shift n).move .left) :=
    { e := Equiv.prodPUnit _, s i := (Z.deg i.1).negOnePow, line _ := by simp, deg _ := rfl
      d i j := by by_cases e : Z.d i.1 j.1 = 0; simp [e]; simp [(Z.d_mem _ _).2 e, Int.negOnePow_add] }
  rw [← K.move .left, K.like (p F) (p G) (f := f ⊡ 𝟙 _), ← tensor_ρ, K.tensor_pure (w := 0) (n := -n) ⟨by simp, by simp⟩]
  · simp; rfl
  · intro i j; by_cases e : mat f i.1 j.1 = 0; simp [p, e]; simp [p, (mat_maps f _ _).2 e]

theorem ρ_shiftMap₂ (x : A ⟶ B) : K.ρ (f ⊡ shiftMap x 1) = (K.tw 1 0).ρ (f ⊡ x) := by
  let p (A F : Cx 𝔅) : Like (A.shift 1 ⊠ F) ((A ⊠ F).shift 1) := { e := .refl _, line _ := rfl, deg _ := by simp; omega, d _ _ := by entries [] }
  rw [comm, comm _ f, ← ρ_shiftMap]; exact (K.like (p A F) (p B G) fun _ _ => by simp [p]).symm

theorem cut_comp : (K.cut s).ρ (f ≫ g) ≤ (K.tw 1 0).nullity f s + K.corank g s := s.cancel <| by
  have a := K.add_le₂ f (exact_snd s.x).null
  have b := K.add_le₂ g (exact_cokernel₂ s.x).null
  rw [ρ_shiftMap₂, ← tensor_ρ, tensor_shift, ← tw_tensor, tensor_ρ, ρ_source, ρ_sec] at a
  rw [ρ_sec, ρ_target] at b
  simp [cut, tensor_ρ, nullity, corank]; linarith [K.mid_of_exact f g (exact_glue (cofibre s.x))]

theorem h_cone : K.h (cone f) = K.h G - K.ρ f + ((K.tw 1 0).h F - (K.tw 1 0).ρ f) := by
  have : K.h (F.shift 1) = _ := K.ρ_shiftMap (𝟙 F) 1
  linarith [K.exact (exact_cokernel₂ f), K.exact (exact_glue (cofibre f)), K.exact (exact_snd f), K.ρ_shiftMap f 1]

theorem h_like (p : Like F G) : K.h F = K.h G := by rw [Theory.h, Theory.h, ← K.comp_iso _ p.map, ← K.iso_comp p.map (𝟙 G)]; simp

theorem h_cut : (K.cut s).h F = K.corank (𝟙 F) s + (K.tw 1 0).nullity (𝟙 F) s := by
  have := K.h_cone (s.x ⊡ 𝟙 F)
  simp only [← K.h_like (coneLike s.x F)] at this
  simp only [Theory.h, ← tensor_id, ← comm _ (𝟙 F), ρ_sec, ρ_source, ρ_target] at this
  simp [-tensor_id, cut, tensor_ρ, this, corank, nullity]; field_simp

theorem rank_mul : K.rank f (s.mul t h e) = K.rank (f ⊡ s.x) t / card s.B.ι := by simp [rank, assoc]; ring

theorem rank_mul_comm : K.rank f (s.mul t h e) = K.rank f (t.mul s rfl rfl) := by simp [rank, assoc, K.right_comm f s.x, mul_comm]

theorem rank_mul_le_left : K.rank f (s.mul t h e) ≤ N' * K.rank f s := by grw [rank_mul, rank_le_source, rank, mul_div_assoc]
theorem rank_mul_le_left' : K.rank f (s.mul t h e) ≤ (K.tw 0 w').rank f s := by grw [rank_mul, rank_le_target, rank]
theorem rank_mul_le_right : K.rank f (s.mul t h e) ≤ (K.tw 0 w).rank f t := by grw [rank_mul_comm, rank_mul_le_left']

theorem le_rank_mul : N' * K.rank f s ≤ K.rank f (s.mul t h e) + (K.tw 0 w).nullity f t := s.cancel <| by
  have := K.nullity_comp (𝟙 F ⊡ s.x) (f ⊡ 𝟙 _) t
  simp [nullity, ρ_sec, ρ_target, rank_tensor, tensor_target] at this
  simp [rank_mul, mul_add, mul_div_cancel₀, nullity]; linarith

theorem nullity_mul : K.nullity f (s.mul t h e) ≤ N' * K.nullity f s + (K.tw 0 w).nullity f t := by
  have := K.le_rank_mul f s t h e; subst e; simp only [nullity, NNReal.coe_mul] at *; linarith

theorem corank_mul : K.corank f (s.mul t h e) ≤ N' * K.corank f s + (K.tw 0 w).corank f t := by
  have := K.le_rank_mul f s t h e; subst h; simp only [nullity, corank, tw_tw, add_zero] at *; linarith

theorem h_cut_mul : (K.cut (s.mul t h e)).h F ≤ N' * (K.cut s).h F + ((K.cut t).tw 0 w).h F := by
  have := (K.tw 1 0).nullity_mul (𝟙 F) s t h e
  simp only [← tw_cut, h_cut, tw_tw, add_zero, zero_add] at *; linarith [K.corank_mul (𝟙 F) s t h e]

@[simp] theorem rank_pow_zero : K.rank f (s.pow 0) = K.ρ f := (congrArg₂ (· / ·) (K.unit f) Nat.cast_one).trans (div_one _)
@[simp] theorem nullity_pow_zero : K.nullity f (s.pow 0) = 0 := by rw [nullity, rank_pow_zero]; simp
@[simp] theorem corank_pow_zero : K.corank f (s.pow 0) = 0 := by rw [corank, rank_pow_zero]; simp

theorem growth {a : ℕ → ℝ} {m : ℝ} (l : 1 ≤ N) (z : a 0 = 0) (p : 0 ≤ m) : ∀ n, (∀ k < n, a (k + 1) ≤ N * a k + m) → a n ≤ n * N ^ n * m
  | 0, _ => by simp [z]
  | n + 1, h => by
    grw [h n (by omega), growth l z p n fun k _ => h k (by omega)]
    have := le_mul_of_one_le_left p (one_le_pow₀ (n := n + 1) (NNReal.one_le_coe.2 l))
    rw [pow_succ] at *; push_cast; linarith

variable {m : ℝ} (l : 1 ≤ N) (p : 0 ≤ m) (n : ℕ)

include l p in
theorem nullity_pow (h : ∀ k < n, (K.tw 0 (k * w)).nullity f s ≤ m) : K.nullity f (s.pow n) ≤ n * N ^ n * m :=
  growth (a := fun n => K.nullity f (s.pow n)) l (nullity_pow_zero ..) p n fun k u => by grw [← h k u, s.pow_succ, nullity_mul]

include l p in
theorem corank_pow (h : ∀ k < n, (K.tw 0 (k * w)).corank f s ≤ m) : K.corank f (s.pow n) ≤ n * N ^ n * m :=
  growth (a := fun n => K.corank f (s.pow n)) l (corank_pow_zero ..) p n fun k u => by grw [← h k u, s.pow_succ, corank_mul]

include l p in
theorem h_cut_pow (h : ∀ k < n, ((K.cut s).tw 0 (k * w)).h F ≤ m) : (K.cut (s.pow n)).h F ≤ n * N ^ n * m :=
  growth (a := fun n => (K.cut (s.pow n)).h F) l (by simp only [h_cut, nullity_pow_zero, corank_pow_zero, add_zero]) p n fun k u => by
    grw [← h k u, s.pow_succ, h_cut_mul]

theorem iso₂ {A' B' : Cx 𝔅} (p : Like A A') (q : Like B B') {x : A ⟶ B} {y : A' ⟶ B'} (h : ∀ i j, p.s j • mat y (q.e i) (p.e j) = q.s i • mat x i j) :
    K.ρ (f ⊡ x) ≤ K.ρ (f ⊡ y) := K.le_of_eq₂ f p.map (inv q.map) (by simp [reassoc_of% p.comm q x y h])

theorem remainder : (K.cut s).rank f t + (K.cut t).rank f s ≤ (K.cut (s.mul t h e)).ρ f := by
  let a : cone (s.x ⊡ 𝟙 t.A) ⟶ cone (s.x ⊡ t.x) := coneMap (𝟙 _) (𝟙 _ ⊡ t.x) (by simp)
  let b : cone (𝟙 s.A ⊡ t.x) ⟶ cone (s.x ⊡ t.x) := coneMap (𝟙 _) (s.x ⊡ 𝟙 _) (by simp)
  let c : cone (s.x ⊡ t.x) ⟶ cone (𝟙 s.B ⊡ t.x) := coneMap (s.x ⊡ 𝟙 _) (𝟙 _) (by simp)
  let d : cone (s.x ⊡ t.x) ⟶ cone (s.x ⊡ 𝟙 t.B) := coneMap (𝟙 _ ⊡ t.x) (𝟙 _) (by simp)
  have n : Null (a ≫ c) := by
    have z : Null (𝟙 (cone (𝟙 (s.B ⊠ t.A)))) := ⟨fromBlocks 0 0 1 0, by
      rintro (i | i) (j | j) <;> try exact zero_mem _
      exact Bundles.When.mono ((s.B ⊠ t.A).one_maps i j) (by dsimp; omega), by simp [fromBlocks_multiply, fromBlocks_add, -neg_add_rev]⟩
    convert comp_null (coneMap (f := s.x ⊡ 𝟙 t.A) (s.x ⊡ 𝟙 _) (𝟙 _) rfl) (null_comp z (coneMap (g := 𝟙 s.B ⊡ t.x) (𝟙 _) (𝟙 _ ⊡ t.x) rfl)) using 1
    ext1; blocks [a, c]
  have u : K.ρ (f ⊡ (𝟙 (cone s.x) ⊡ t.x)) ≤ K.ρ (f ⊡ (a ≫ d)) := K.iso₂ f (coneLike ..) (coneLike ..) <| by
    rintro ⟨i | i, _⟩ ⟨j | j, _⟩ <;> blocks [a, d, one_apply]
  have v : K.ρ (f ⊡ (s.x ⊡ 𝟙 (cone t.x))) ≤ K.ρ (f ⊡ (b ≫ c)) :=
    K.iso₂ f (likeCone _ _ s.source.d s.source.deg) (likeCone _ _ s.target.d s.target.deg) <| by rintro ⟨_, i | i⟩ ⟨_, j | j⟩ <;> blocks [b, c, one_apply]
  grw [le_left₂, assoc, right_comm] at u
  grw [le_right₂, assoc] at v
  simp only [rank, cut, smul_ρ, tensor_ρ]
  grw [u, v, ← K.add_le₂ f n]; apply le_of_eq; simp; ring

include l p in
theorem remainder_pow (h : ∀ k < n, (((K.cut s).cut s).tw 0 (k * w)).h F ≤ m) :
    n * ((K.cut s).tw 0 (n * w - w)).ρ f ≤ (K.cut (s.pow n)).ρ f + n ^ 2 * N ^ n * m := by
  have o (K : Theory 𝔅) {w N} (s : Sec 𝔅 w N) : (K.tw 0 w).ρ f ≤ K.rank f s + (K.cut s).h F := by
    have := K.corank_comp (𝟙 F) f s
    rw [Category.id_comp, corank] at this; linarith [K.h_cut (F := F) s, (K.tw 1 0).nullity_nonneg (𝟙 F) s]
  induction n generalizing K with
  | zero => simp
  | succ n i =>
    have a := i (K.tw 0 w) fun k u => by simpa [add_mul, add_comm] using h (k + 1) (by omega)
    have b := (K.cut s).h_cut_pow s l p n fun k u => h k (by omega)
    have c := o (K.cut (s.pow n)) s
    have d : _ ≤ (K.cut (s.pow (n + 1))).ρ f := K.remainder f (s.pow n) s (w'' := (n + 1 : ℕ) * w) (by simp [add_mul]) (pow_succ ..).symm
    rw [cut_comm] at c
    simp only [tw_cut, tw_tw, add_zero, add_sub_cancel] at a
    rw [show ((n + 1 : ℕ) : ℝ) * w - w = n * w by push_cast; ring]
    have e : (n + 1) ^ 2 * N ^ n * m ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * N ^ (n + 1) * m := by push_cast; gcongr; exact n.le_succ
    have : ((n + 1 : ℕ) : ℝ) * ((K.cut s).tw 0 (n * w)).ρ f = (n + 1) * ((K.cut s).tw 0 (n * w)).ρ f := by simp
    linarith [o (K.cut s) (s.pow n), show 0 ≤ N ^ n * m by positivity]

end Theory
end SteinbergForms.Round
