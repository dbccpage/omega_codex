import Gln.GaussianModel.SteinbergRankThree.Generation.GridTests.ModuleSemiring
import Gln.GaussianModel.SteinbergRankThree.Generation.GridTests.Taylor
import Gln.GaussianModel.SteinbergRankThree.Generation.GridTests.ApproximatelyAffineMatrices
import Gln.GaussianModel.SteinbergRankThree.Generation.PeakSections.Main

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration.Patch
open Half Submodule
open scoped NNReal MatrixGroups

theorem Mod.exists_le {Q : Type*} [IdemCommSemiring Q] {μ : Modulus Q} (M : Q) (b : Mod μ) (h : M ≤ b.val) : ∃ a : Mod μ, a.val = M ∧ a ≤ b :=
  ⟨⟨M, (mul_le_mul' h le_rfl).trans b.2⟩, rfl, Mod.of_le h⟩

variable [Datum] {𝕜 : Coef} {X G P : Type} [Leaf P] {R L j : ℕ} {ρ σ : X → ℝ≥0} {Y : Set X} {M : Submodule 𝕜.int (X → Cl)}

def offset (R L : ℕ) (w y : P) (i : Var P) : Cl := (ℓ ^ R * coord y i - ℓ ^ R * coord w i) / ℓ ^ L

theorem offset_spec (R L) (w y : P) (i) : ℓ ^ R * coord y i = ℓ ^ R * coord w i + ℓ ^ L * offset R L w y i := by
  rw [offset, mul_div_cancel₀ _ (pow_ne_zero _ ell_ne), add_sub_cancel]

theorem nnnorm_offset (R L) (w y : P) (i) : ‖offset R L w y i‖₊ = ℓ ^ L / ℓ ^ R * ‖coord y i - coord w i‖₊ := by
  simp [offset, ← mul_sub]; ring

theorem mem_of_offset (hL : 2 * R < L) {w y : P} (m : w ∈ region P R) (h : ‖offset R L w y‖₊ ≤ 1) : y ∈ region P R := by
  have p := ell_pos
  refine disc_subset_region m (r := ℓ ^ R / ℓ ^ L) (mul_height_lt m ?_) fun i => ?_
  · rw [div_mul_eq_mul_div, div_lt_one (by positivity), ← pow_add]; exact pow_lt_pow_right₀ one_lt_ell (by omega)
  · have := pi_nnnorm_le_iff.1 h i
    rwa [nnnorm_offset, ← le_div_iff₀' (by positivity), one_div_div] at this

theorem Bd_mono (h : ∀ a ∈ Y, ρ a ≤ σ a) : Bd 𝕜 Y ρ ≤ Bd 𝕜 Y σ := fun _ k a m => (k a m).trans (h a m)

theorem Bd_mul : Bd 𝕜 Y ρ * Bd 𝕜 Y σ ≤ Bd 𝕜 Y (ρ * σ) :=
  mul_le.2 fun f h g k a m => (nnnorm_mul (f a) (g a)).trans_le (mul_le_mul' (h a m) (k a m))

theorem mul_Bd (h : M ≤ Bd 𝕜 Y 1) : M * Bd 𝕜 Y ρ ≤ Bd 𝕜 Y ρ := by grw [h, Bd_mul, one_mul]

theorem pull_le_Bd (x : X → P) {W τ} (h : ∀ a ∈ Y, x a ∈ W) : pull x (Sec 𝕜 W τ) ≤ Bd 𝕜 Y fun a => τ (x a) := by
  rintro _ ⟨f, k, rfl⟩ a m; exact k.2 _ (h a m)

theorem choices_le_Bd (u : X → G) : choices 𝕜 u ≤ Bd 𝕜 Y 1 := (span_family_le_iff (t := ind u)).2 fun w a _ => by
  classical
  rw [ind_apply]; split_ifs <;> simp

omit [Leaf P] in
theorem pull_span_family (x : X → P) (t : G → P → Cl) : pull x (sp 𝕜 t) = sp 𝕜 fun i a => t i (x a) :=
  (Submodule.map_span ..).trans (congrArg _ (Set.range_comp ..).symm)

omit [Leaf P] in
theorem pull_span (x : X → P) (f : P → Cl) : pull x (𝕜.int ∙ f) = 𝕜.int ∙ f ∘ x := (Submodule.map_span ..).trans (congrArg _ Set.image_singleton)

omit [Leaf P] in
theorem pull_mult (x : X → P) (n) : pull (𝕜 := 𝕜) x (mult _ _ n) = mult _ _ n := pull_span ..

variable (𝕜) in
def modulus {x : X → Hs} (hx : ∀ a, x a ∈ region Hs R) (ρ : X → ℝ≥0) : Modulus (Submodule 𝕜.int (X → Cl)) where
  A := pull x (Sec 𝕜 (region Hs R) 1)
  Z := Bd 𝕜 .univ ρ
  one_le := one_le.2 ⟨1, (Integral 𝕜 _).one_mem, rfl⟩
  mul_le := (map_mul (pull x) ..).ge.trans (pull_mono x (Integral 𝕜 _).isIdempotentElem_toSubmodule.le)
  null := mul_Bd (pull_le_Bd x fun a _ => hx a)

theorem modulus_A {x : X → Hs} (hx : ∀ a, x a ∈ region Hs R) : (modulus 𝕜 hx ρ).A = pull x (Sec 𝕜 (region Hs R) 1) := rfl
theorem modulus_Z {x : X → Hs} (hx : ∀ a, x a ∈ region Hs R) : (modulus 𝕜 hx ρ).Z = Bd 𝕜 .univ ρ := rfl

def bounded {x : X → Hs} (hx : ∀ a, x a ∈ region Hs R) (ρ : X → ℝ≥0) (h : M ≤ Bd 𝕜 .univ 1) : Mod (modulus 𝕜 hx ρ) := ⟨M, mul_Bd h⟩

variable (𝕜 R L) in
structure Follows (z : Hs) (m : Submodule 𝕜.int (Hs → Cl)) (V : Hs → Cl) (s s' : Grid j → SL(3, ℚ_[ℓ])) : Prop where
  mem : V ∈ m
  linear : linear 𝕜 R z ≤ m
  le : m ≤ Sec 𝕜 (region Hs R) 1
  grid : ∃ ζ : 𝕜.int, ∀ w i, ∃ p : 𝕜.int, ∃ q ∈ Sec 𝕜 (region Hs R) 1 * m,
    scaled R i (s w • z) = scaled R i z + ℓ ^ L * (ζ * w (0, i) + w (1, i) + ℓ ^ j * p) ∧
      ∀ x, scaled R i (s' w • x) = scaled R i (s w • z) + (scaled R i x - scaled R i z) + ℓ ^ L * (w (0, i) * V x + ℓ ^ j * q x)

set_option maxHeartbeats 400000 in
theorem tested_of_points_in_grid_discs [Finite G] {z m₀ V₀} {s s' : Grid j → SL(3, ℚ_[ℓ])} (F : Follows 𝕜 R L z m₀ V₀ s s') (hL : 2 * R < L) (hz : z ∈ region Hs R)
    (has : 𝕜.Has z) (maps : ∀ w, ∀ x ∈ region Hs R, (s w • z, s' w • x) ∈ region _ R) {N e a c k : ℕ} (N0 : N ≠ 0)
    (he : e = gridDegree ℓ 4 j (2 * N)) (ha : (L + 1) * e + 2 * (L + j) * N ≤ a) (ek : e + N ≤ k)
    {x : X → Hs} (hx : ∀ a, x a ∈ region Hs R) (u : X → Grid j) (γ : X → G) (y : X → Hs × Hs)
    (hy : ∀ a, ‖offset R (L + j) (s (u a) • z, s' (u a) • x a) (y a)‖₊ ≤ 1) (hρ : ∀ a, ‖offset R (L + j) (s (u a) • z, s' (u a) • x a) (y a)‖₊ ^ N ≤ ρ a)
    {l m V U S S' : Mod (modulus 𝕜 hx ρ)} {n : ℕ} (l0 : l ^ n ≤ 0) (m1 : m ≤ 1) (hl : l.val = ell 𝕜 X) (hm : m.val = pull x m₀)
    (hV : V.val = 𝕜.int ∙ V₀ ∘ x) (hU : U.val = choices 𝕜 u) (bound : ell 𝕜 X ^ c * S'.val ≤ choices 𝕜 γ * pull y (Sec 𝕜 (region _ R) 1))
    (imitate : ∀ d ≤ k, choices 𝕜 γ * pull y (differences 𝕜 R ^ d * affine 𝕜 R ^ k) ≤
      S.val + choices 𝕜 γ * pull y (mult _ _ (ℓ ^ (a + 1)) * differences 𝕜 R ^ d * Sec 𝕜 (region _ R) 1) + Bd 𝕜 .univ ρ) :
    Mod.JetModuleInequalities l m V U S S' a c e N := by
  obtain ⟨ζ, grid⟩ := F.grid
  choose p q hq ep eq using grid
  have yR (a) := mem_of_offset (by omega) (maps _ _ (hx a)) (hy a)
  obtain ⟨t, ht⟩ : ∃ t, t = fun i a => offset R (L + j) (s (u a) • z, s' (u a) • x a) (y a) i := ⟨_, rfl⟩
  have tθ (i a) : ‖t i a‖₊ ≤ ‖offset R (L + j) (s (u a) • z, s' (u a) • x a) (y a)‖₊ := ht ▸ nnnorm_le_pi_nnnorm _ i
  have e₁ (i a) : scaled R i (y a).1 = scaled R i (s (u a) • z) + ℓ ^ (L + j) * t (Sum.inl i) a := ht ▸ offset_spec R _ (s (u a) • z, s' (u a) • x a) (y a) (Sum.inl i)
  have e₂ (i a) : scaled R i (y a).2 = scaled R i (s' (u a) • x a) + ℓ ^ (L + j) * t (Sum.inr i) a := ht ▸ offset_spec R _ (s (u a) • z, s' (u a) • x a) (y a) (Sum.inr i)
  have lift {M} (h : M ≤ Bd 𝕜 .univ 1) : ∃ b : Mod (modulus 𝕜 hx ρ), b.val = M := ⟨bounded hx ρ h, rfl⟩
  obtain ⟨A, hA⟩ := lift (pull_le_Bd x (τ := 1) fun a _ => hx a)
  obtain ⟨I, hI⟩ := lift (pull_le_Bd y (τ := 1) fun a _ => yR a)
  obtain ⟨E, hE⟩ := lift (choices_le_Bd γ)
  obtain ⟨T, hT⟩ := @lift (sp 𝕜 t) (span_family_le_iff.2 fun i a _ => (tθ i a).trans (hy a))
  obtain ⟨ξ, hξ⟩ := @lift (sp 𝕜 fun i a => scaled R i (y a).1) (span_family_le_iff.2 fun i a _ => (scaled_mem (𝕜 := 𝕜) i).2 _ (mem_region_prod.1 (yR a)).1)
  have A1 : A ≤ 1 := Mod.le_def.2 (by rw [hA, map_one, mul_one]; exact le_self_add)
  have U1 : 1 ≤ U := Mod.of_le (hU ▸ one_le_choices u)
  have l1 : l ≤ 1 := Mod.of_le (hl ▸ ell_le)
  have mq (i) : (fun a => q (u a) i (x a)) ∈ (U * (A * m)).val := by
    rw [map_mul, map_mul, hU, hA, hm, ← map_mul]; exact glue_mem u (f := fun w => q w i ∘ x) fun w => ⟨_, hq w i, rfl⟩
  have mU (f : Grid j → 𝕜.int) : (fun a => (f (u a)).1) ∈ U.val := by simpa only [hU, mul_one] using glue_mem u fun w => const_mem (f w)
  have mv (i) : (fun a => scaled R i (x a) - scaled R i z) ∈ m.val := hm ▸ ⟨_, F.linear (mem_span_family _ i), rfl⟩
  have mV : V₀ ∘ x ∈ m.val := hm ▸ ⟨_, F.mem, rfl⟩
  have mδ (i) := glue_mem u fun w => add_mem (mv i) (natCast_mul_mem (ℓ ^ L * w (0, i)) mV)
  rw [← hU, ← map_mul] at mδ
  obtain ⟨τ, hτ, τT⟩ := Mod.exists_le (sp 𝕜 fun i => t (Sum.inr i) - t (Sum.inl i)) T (hT ▸ span_family_le_iff.2 fun i => sub_mem (mem_span_family t _) (mem_span_family t _))
  obtain ⟨τ', hτ', lτ⟩ := Mod.exists_le (sp 𝕜 fun i a => t (Sum.inr i) a - t (Sum.inl i) a + q (u a) i (x a)) (τ + U * (A * m))
    (span_family_le_iff.2 fun i => add_mem_sup (hτ.ge (mem_span_family _ i)) (mq i))
  obtain ⟨t', ht', lt⟩ := Mod.exists_le (sp 𝕜 fun i a => t (Sum.inl i) a + p (u a) i) (T + U) (span_family_le_iff.2 fun i => add_mem_sup (hT.ge (mem_span_family t _)) (mU (p · i)))
  obtain ⟨η, hη, lη⟩ := Mod.exists_le (sp 𝕜 fun i a => scaled R i (y a).1 - scaled R i z) (ξ + 1)
    (span_family_le_iff.2 fun i => sub_mem_sup (hξ.ge (mem_span_family _ i)) (const_mem ⟨_, value_mem (scaled_mem i) hz has⟩))
  obtain ⟨D, hD, lD⟩ := Mod.exists_le (sp 𝕜 fun i a => scaled R i (y a).2 - scaled R i (y a).1) (U * m + τ') (span_family_le_iff.2 fun i =>
    mem_of_eq (add_mem_sup (mδ i) (natCast_mul_mem (ℓ ^ (L + j)) (hτ'.ge (mem_span_family _ i)))) fun a => by simp [e₁, e₂, eq]; ring)
  have gτ : τ ≤ τ' + U * (A * m) := Mod.of_le (hτ ▸ span_family_le_iff.2 fun i => mem_of_eq (sub_mem_sup (hτ'.ge (mem_span_family _ i)) (mq i)) (by simp))
  have gT : T ≤ t' + U + τ := Mod.of_le <| hT ▸ span_family_le_iff.2 <| Sum.forall.2
    ⟨fun i => mem_of_eq (mem_sup_left (sub_mem_sup (ht'.ge (mem_span_family _ i)) (mU (p · i)))) (by simp),
      fun i => mem_of_eq (add_mem_sup (sub_mem_sup (ht'.ge (mem_span_family _ i)) (mU (p · i))) (hτ.ge (mem_span_family _ i))) (by simp)⟩
  have rt : l ^ (L + j) * t' ≤ η + U := Mod.of_le <| by
    rw [map_mul, map_pow, hl, ht', ell_pow_mul_span_family_le_iff]
    exact fun i => mem_of_eq (sub_mem_sup (hη.ge (mem_span_family _ i)) (mU fun w => ℓ ^ L * (ζ * w (0, i) + w (1, i)))) fun a => by simp [e₁, ep]; ring
  have rτ : l ^ (L + j) * τ' ≤ D + U * m := Mod.of_le <| by
    rw [map_mul, map_pow, hl, hτ', ell_pow_mul_span_family_le_iff]
    exact fun i => mem_of_eq (sub_mem_sup (hD.ge (mem_span_family _ i)) (mδ i)) fun a => by simp [e₁, e₂, eq]; ring
  grw [A1, one_mul] at lτ gτ
  have up (b) : b ≤ U * b := le_mul_of_one_le_left' U1
  have swap {b b'} (h : b ≤ b' + U * m) : m + b ≤ U * (m + b') :=
    Mod.add_le (Mod.le_left.trans (up _)) (by grw [h, mul_add, add_comm, ← up b'])
  have pD : pull y (differences 𝕜 R) = D.val := (pull_span_family ..).trans hD.symm
  have pA : pull y (affine 𝕜 R) = (1 + ξ + D).val := by
    change pull y (1 + sp 𝕜 _ + _) = _; simp only [map_add, map_one, pull_span_family, pD, hξ]
  have f1 : 1 ≤ 1 + ξ + D := Mod.le_left.trans Mod.le_left
  have fη : η ≤ 1 + ξ + D := (lη.trans_eq (add_comm ..)).trans Mod.le_left
  have down {b} (h : 1 ≤ b) : U ≤ U * b := le_mul_of_one_le_right' h
  have o1 := down (b := 1 + t' + (m + τ')) (Mod.le_left.trans Mod.le_left)
  refine Mod.jetModuleInequalities_of_le (𝔬 := 1 + t' + (m + τ')) (D := D) (I := I) (r := L + j) l1 l0 m1 U1 (Mod.of_le (by rw [map_mul, hU]; exact choices_mul_le u))
    (Mod.of_le (b := E) (hE ▸ one_le_choices γ)) (Mod.of_le (by rw [map_mul, hE]; exact choices_mul_le γ)) f1 ?_ τT (swap lτ) (swap gτ) ?_ ?_
    (by grw [lD, mul_add, ← up τ']) ?_ (by grind) ek ?_ (Mod.of_le (by simpa only [map_mul, map_pow, hl, hE, hI] using bound)) (fun d h => ?_) ?_
  · refine Mod.of_le_add (le_add_left ?_)
    suffices ∀ n : ℕ, sp 𝕜 t ^ n ≤ Bd 𝕜 .univ fun a => ‖offset R (L + j) (s (u a) • z, s' (u a) • x a) (y a)‖₊ ^ n by
      rw [map_pow, hT]; exact (this N).trans (Bd_mono fun a _ => hρ a)
    intro n; induction n with
    | zero => exact one_le.2 (by simp)
    | succ n ih => exact (mul_le_mul' ih (span_family_le_iff (M := Bd ..).2 fun i a _ => tθ i a)).trans Bd_mul
  · exact Mod.add_le (Mod.add_le (Mod.le_left.trans (up _)) (lt.trans (Mod.add_le (Mod.le_right.trans (up _)) (down Mod.le_left)))) (by grw [swap lτ, m1, τT])
  · exact Mod.add_le (U1.trans o1) (gT.trans (Mod.add_le (Mod.add_le ((Mod.le_right.trans Mod.le_left).trans (up _)) o1)
      (Mod.le_right.trans ((swap gτ).trans (mul_le_mul' le_rfl Mod.le_right)))))
  · have b := pow_le_one' l1 (L + j)
    simp only [mul_add (l ^ _)]; grw [rt, rτ, b, m1]; simp only [mul_one]
    exact Mod.add_le (Mod.add_le (f1.trans (up _)) (Mod.add_le (fη.trans (up _)) (down f1)))
      (Mod.add_le (f1.trans (up _)) (Mod.add_le (Mod.le_right.trans (up _)) (down f1)))
  · refine le_trans (b := U * (A * (1 + T) ^ N)) (Mod.of_le_add ?_) (by grw [A1, one_mul])
    simp only [map_mul, map_pow, map_add, map_one, hI, hU, hA, hT]
    exact (taylor_le (L := L + j) (w := fun w x => (s w • z, s' w • x)) (by omega) u hx (fun w => by is_fn) maps (fun i a => ht ▸ offset_spec ..) tθ hy N).trans
      (add_le_add le_rfl (Bd_mono fun a _ => hρ a))
  · exact Mod.of_le_add (by simpa only [map_mul, map_pow, map_add, pA, pD, pull_mult, mult_pow, hl, hE, hI, modulus_Z] using imitate d h)
  · refine le_trans (b := ((m + D) * (1 + η + (m + D))) ^ (e + N) + l ^ (a + 1) * U * ((m + τ') * (1 + t' + (m + τ'))) ^ (e + N)) (Mod.of_le ?_)
      (by grw [Mod.add_le (Mod.add_le f1 fη) (Mod.add_le (m1.trans f1) Mod.le_right)])
    simp only [map_mul, map_pow, map_add, map_one, hl, hV, hU, hτ', ht', hη, hD]
    exact lagrange_le (ζ := ζ) mV mv he ha N0 u (fun i a => by simp [e₁, ep]; ring) fun i a => by simp [e₁, e₂, eq]; ring

end SteinbergRankThree.CoordinateGeneration.Patch
