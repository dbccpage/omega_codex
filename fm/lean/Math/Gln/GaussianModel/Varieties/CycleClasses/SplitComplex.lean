import Gln.GaussianModel.Varieties.CycleClasses.Convolution

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open Filter GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Jets Function CategoryTheory
open Fintype (card)

section
variable {σ ι κ μ : Type} [Fintype σ] [DecidableEq σ] {X : Variety Qbar} (x : X.System σ) (c : ℕ)

omit [Fintype σ] [DecidableEq σ] in
private theorem pow_eq [DecidableEq ι] (j) : x.scale.pow ι j c = x.val j ^ c • 1 := (Matrix.smul_one_eq_diagonal _).symm

structure Link (a b : ℤ) where
  (ι κ : Idx)
  f : Matrix ι κ X.A
  h : σ → Matrix κ ι X.A
  maps : x.scale.Maps a b f
  maps' (j) : x.scale.Maps b (a + c) (h j)
  eq (j) : f * h j * f = x.val j ^ c • f

namespace Link
variable {x c} {a b : ℤ} (s : Link x c a b)

def rel : Matrix (σ × s.ι) s.ι X.A := .of fun p => (x.val p.1 ^ c • 1 - s.f * s.h p.1 : Matrix s.ι s.ι X.A) p.2

def inc (j : σ) : Matrix s.ι (σ × s.ι) X.A := (1 : Matrix (σ × s.ι) _ _).submatrix (j, ·) id

theorem inc_rel (j) : s.inc j * s.rel = x.val j ^ c • 1 - s.f * s.h j := by
  ext p q; simp [inc, Matrix.mul_apply, Matrix.one_apply (i := (j, p))]; rfl

theorem rel_f : s.rel * s.f = 0 := Matrix.ext fun p => congrFun₂ (show (x.val p.1 ^ c • 1 - s.f * s.h p.1 : Matrix s.ι s.ι X.A) * s.f = 0 by rw [Matrix.sub_mul, s.eq, Matrix.smul_mul, Matrix.one_mul, sub_self]) p.2

abbrev next : Link x c (a - c) a where
  ι := .of (σ × s.ι)
  κ := s.ι
  f := s.rel
  h := s.inc
  maps p := (pow_eq (ι := s.ι) x c p.1 ▸ ((x.scale.maps_pow p.1 rfl).sub (s.maps.mul (s.maps' p.1))).cast : x.scale.Maps (a - c) a (x.val p.1 ^ c • 1 - s.f * s.h p.1)) p.2
  maps' _ _ := (x.scale.maps_one (a := 0).cast (a' := a) (b' := a - c + c)) _
  eq j := by rw [Matrix.mul_assoc, inc_rel]; simp [Matrix.mul_sub, ← Matrix.mul_assoc, rel_f]

variable (c a b) in
def tw : ℕ → ℤ
  | 0 => b
  | p + 1 => p.rec a fun _ t => t - c

def nth : ∀ p, Link x c (tw c a b (p + 1)) (tw c a b p)
  | 0 => s
  | p + 1 => (nth p).next

def cx : Jets.Cx x.scale (tw c a b) := ⟨fun p => (s.nth p).κ, fun p => (s.nth p).f, fun p => (s.nth p).maps, fun p => (s.nth p).rel_f⟩

theorem split (n) : s.cx.Split c n := fun j => ⟨fun p => (s.nth p).h j, fun p => (s.nth p).maps' j, fun p _ =>
  (add_eq_of_eq_sub' ((s.nth p).inc_rel j)).trans (pow_eq ..).symm⟩

theorem card_le : ∀ p, card (s.cx.V p) + card (s.cx.V (p + 1)) ≤ (card σ + 1) ^ p * (card s.κ + card s.ι)
  | 0 => (one_mul _).ge
  | p + 1 => by
    grw [pow_succ', mul_assoc, ← card_le p, show card (s.cx.V (p + 1 + 1)) = card σ * card (s.cx.V (p + 1)) from Fintype.card_prod ..]
    linarith [Nat.zero_le ((card σ + 1) * card (s.cx.V p))]

end Link

variable {x c} {tw : ℕ → ℤ} {L : Jets.Cx x.scale tw}

omit [Fintype σ] [DecidableEq σ] in
theorem exists_sheaf (s : ∀ n, L.Split c n) : ∃ B : X.Mod, X.Bundle B ∧ ∃ v, L.tail.Presents B v := by
  have k {ι κ : Type} [Fintype ι] (f : Matrix ι κ X.A) : mulMat X.A f = f.vecMulLinear := LinearMap.ext fun m => funext fun j => by
    simp [mulMat_apply, Matrix.vecMul, dotProduct, mul_comm]
  let B := (syz (plain X) L 1).toMod
  let q : (L.V 1 → X.A) →ₗ[X.A] B := Submodule.mkQ _
  let d : B →ₗ[X.A] L.V 0 → X.A := (toTerm (plain X) L 0).hom
  have e : Exact (L.d 1).vecMulLinear q := k (L.d 1) ▸ LinearMap.exact_map_mkQ_range _
  have l : Fintype.linearCombination X.A (fun i => q (Pi.single i 1)) = q := by ext; simp
  have mem (i) : q (Pi.single i 1) ∈ B.deg (-tw 1 • x.deg) := (Rep.toCoker (step (plain X) L 1)).mod.map_mem <| Mod.mem_pi.2 fun j =>
    show (Pi.single i 1 : L.V 1 → X.A) j ∈ X.deg _ by by_cases h : j = i <;> simp [h, X.one_mem]
  refine ⟨B, ⟨.of_surjective q (Submodule.mkQ_surjective _), IsBundle.flatOn (x := x) (c := c) (B := B.twist ((-tw 1 - c) • x.deg)) (N := card (L.V 1)) fun j => ?_⟩,
    _, mem, fun r => (LinearMap.congr_fun l (L.d 1 r)).trans ((e _).2 ⟨Pi.single r 1, by simp; rfl⟩), ?_, ?_⟩
  · obtain ⟨h, m, z⟩ := s 1 j
    refine ⟨L.V 1, fun i => q (Pi.single i 1), fun i => x.val j ^ c • .proj i ∘ₗ mulMat X.A (h 0) ∘ₗ d, le_rfl, fun i => show _ ∈ B.deg _ by convert mem i using 2; module,
      fun i g b n => ?_, (Submodule.mkQ_surjective _).forall.2 fun (b : _ → X.A) => (LinearMap.congr_fun l (x.val j ^ c • mulMat X.A (h 0) (mulMat X.A (L.d 0) b))).trans ?_⟩
    · refine X.mul_mem (x.scale.pow_mem j c) (show mulMat X.A (h 0) (d b) i ∈ X.deg g from ?_) (by module)
      rw [mulMat_apply]
      exact Submodule.sum_mem _ fun r _ => X.mul_mem (m 0 r i) (Mod.mem_pi.1 ((toTerm (plain X) L 0).mod.map_mem n) r) (by module)
    · rw [mulMat_mul, eq_sub_of_add_eq (z 0 one_pos), k, Matrix.vecMulLinear_apply, Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, map_smul, map_sub,
        show q (Matrix.vecMul _ (L.d (0 + 1))) = 0 from e.apply_apply_eq_zero _, sub_zero, pow_eq, Matrix.vecMul_smul, Matrix.vecMul_one, map_smul, two_mul, pow_add, mul_smul]
  · erw [l]; exact .of_surjective (Submodule.mkQ_surjective _)
  · erw [l]; exact .of_exact e

variable {R : Type} [OpField R] [Algebra Qbar R] (M : X.Rep R) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq μ] {a₂ a₁ a₀ : ℤ} {f : Matrix ι μ X.A} {g : Matrix μ κ X.A}

abbrev onMat (h : x.scale.Maps a₂ a₁ f) : copies M ι (a₂ • x.deg) ⟶ copies M μ (a₁ • x.deg) := mat M f fun i j => sub_smul a₁ _ x.deg ▸ h i j

omit [DecidableEq σ] in
theorem splits_le [LinearOrder σ] [Spaced M] (s : x.scale.Splits c a₂ a₁ a₀ f g) {d} {ε : ℝ} (h : ∀ q : ℤ, |q| ≤ card σ * c →
    card ι * defect M x.form (d + (q + a₂) • x.deg) + card μ * defect M x.form (d + (q + a₁) • x.deg) ≤ ε) :
    dim (Rep.ker (onMat M s.right)) d ≤ linearMapRealRank ((onMat M s.left).part d) + loss σ c * ε := by
  have H {ι κ : Type} [Fintype ι] [Fintype κ] {a b} {f : Matrix ι κ X.A} (h : x.scale.Maps a (b + c) f) :
      ∃ u : copies M ι (a • x.deg) ⟶ (copies M κ (b • x.deg)).twist (c • x.deg), ∀ m, u m = mulMat M f m :=
    ⟨onMat M h ≫ ⟨⟨.id, fun l => Mod.mem_pi.2 fun i => show _ ∈ M.deg _ by rw [add_right_comm, add_assoc, ← natCast_zsmul, ← add_smul]; exact Mod.mem_pi.1 l i⟩,
      fun _ _ => rfl⟩, fun _ => rfl⟩
  have := exact_le (g := d) (c := c) (ε := ε) x (onMat M s.left) (onMat M s.right)
    (fun m => (mulMat_mul (M := M) _ _ m).trans (funext <| by simp [s.zero, mulMat_apply]; exact fun _ => rfl)) (fun j => by
      obtain ⟨h, h', a, b, e⟩ := s.out j
      refine ⟨(H a).choose, (H b).choose, fun (m : _ → M) => congr($((H a).choose_spec _) + mulMat M f $((H b).choose_spec m)).trans ?_⟩
      refine show mulMat M _ (mulMat M _ m) + mulMat M _ (mulMat M _ m) = x.val j ^ c • m from funext fun i => ?_
      simp only [mulMat_mul, Pi.add_apply, mulMat_apply, ← Finset.sum_add_distrib, ← add_smul, ← Matrix.add_apply, e]
      simp [Scale.pow, Matrix.diagonal_apply]) fun q l => (add_le_add (defect_pow ..) (defect_pow ..)).trans (by simpa [add_smul, add_assoc] using h q l)
  rw [dim_ker]; linarith

end

variable {I : Type*} {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {s : Stages S I} {N : I → ℝ} {μ : I → Idx}

variable (X s N μ) in
structure Split where
  {c : ℕ}
  {a b : ℤ}
  {ι κ : I → Idx}
  {f : ∀ i, Matrix (ι i) (μ i) (X.prod X).A}
  {g : ∀ i, Matrix (μ i) (κ i) (X.prod X).A}
  pos (i) : 0 < N i
  splits (i) : (s.axes₂ X i).scale.Splits c a 0 b (f i) (g i)
  card_le : ∃ C ≥ 0, ∀ i, (card (μ i) + card (ι i) : ℕ) * s.vol i ≤ C * N i

namespace Split
variable (p : Split X s N μ)

def link (i) : Link (s.axes₂ X i) p.c p.a 0 := ⟨p.ι i, μ i, p.f i, fun j => ((p.splits i).out j).choose_spec.choose, (p.splits i).left,
  fun j => ((p.splits i).out j).choose_spec.choose_spec.2.1, fun j => by
    have := congrArg (p.f i * ·) ((p.splits i).out j).choose_spec.choose_spec.2.2
    generalize ((p.splits i).out j).choose_spec.choose = h at this ⊢
    simpa [Matrix.mul_add, ← Matrix.mul_assoc, (p.splits i).zero, pow_eq] using this⟩

def kernel : Kernel X s N := ⟨p.pos, fun i => (p.link i).cx, fun i => (p.link i).split, fun n =>
  have ⟨C, C0, l⟩ := p.card_le
  ⟨((card (Fin ((S.prod S).width + 1)) + 1) ^ n : ℕ) * C, by positivity, fun i => by
    grw [mul_assoc, ← l, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_self_add.trans ((p.link i).card_le n))) (s.vol_pos i).le⟩,
  _, fun i => (exists_sheaf (p.link i).split).choose_spec.1, fun i => (exists_sheaf (p.link i).split).choose_spec.2⟩

theorem near {R : Type} [OpField R] [Algebra Qbar R] {o : Order I} {M : Family (X.prod X) R I} {d : I → (X.prod X).G}
    (h : ∀ q, |q| ≤ p.kernel.radius 3 → o.times s.vol fun i => defect (M i) (s.axes₂ X i).form (d i + q • (s.axes₂ X i).deg)) :
    (o.times N fun i => dim (syz (M i) (p.kernel.cx i) 1) (d i) - linearMapRealRank ((step (M i) (p.kernel.cx i) 0).part (d i))) ∧
      o.times N fun i => dim (Rep.ker (onMat (M i) (p.splits i).right)) (d i) - linearMapRealRank ((step (M i) (p.kernel.cx i) 0).part (d i)) := by
  obtain ⟨ε, small, le⟩ := p.kernel.exists_error h
  constructor <;> refine Order.le _ small fun i => ?_
  · rw [lrank_step, ← dim_ker]
    exact dim_ker_toTerm _ (p.kernel.split i) fun r m => le i r (by grind)
  · exact sub_le_iff_le_add'.2 (splits_le (M i) (p.splits i) fun q l => (add_le_add (le i 1 (by omega) q l) (le i 0 (by omega) q l)).trans_eq (two_mul _).symm)

abbrev comap {J : Type*} (f : J → I) : Split X (s.comap f) (N ∘ f) (μ <| f ·) :=
  ⟨fun j => p.pos (f j), fun j => p.splits (f j), p.card_le.imp fun _ h => ⟨h.1, fun j => h.2 (f j)⟩⟩

variable (X) in
abbrev flip : Map (X.prod X) (X.prod X) := (X.snd X).pair (X.fst X)

omit e in
theorem flip_tmul (a b : X.A) : (flip X).ring (a ⊗ₜ b) = b ⊗ₜ a := (Algebra.TensorProduct.tmul_mul_tmul 1 b a 1).trans (by rw [one_mul, mul_one])

omit e in
theorem flip_flip (a) : (flip X).ring ((flip X).ring a) = a := congr($(show (flip X).comp (flip X) = .id _ by simp).ring a)

abbrev swap : Split X s N μ where
  __ := p
  f i := (p.f i).map (flip X).ring
  g i := (p.g i).map (flip X).ring
  splits i := by
    have k {ι κ a b} {f : Matrix ι κ _} (h : (s.axes₂ X i).scale.Maps a b f) : (s.axes₂ X i).scale.Maps a b (f.map (flip X).ring) := fun p q =>
      (congrArg (X.prod X).deg (Prod.ext (zero_add _) (add_zero _))).le ((flip X).map_mem (h p q))
    have v (j) : (s.axes₂ X i).val j = (∏ b, (e.system b).val ((S.prod S).axis j (.inl b)) ^ s.u i b) ⊗ₜ[Qbar] ∏ b, (e.system b).val ((S.prod S).axis j (.inr b)) ^ s.u i b := by
      rw [show ∀ a b : X.A, a ⊗ₜ[Qbar] b = (X.fst X).ring a * (X.snd X).ring b from fun a b => (flip_tmul b a).symm.trans (mul_comm (G := (X.prod X).A) ..)]
      simp only [Embedded.axes, Blocks.axes, map_prod, map_pow, Fintype.prod_sum_type, map_mul]
      congr! 3 <;> exact MvPolynomial.aeval_X ..
    refine ⟨k (p.splits i).left, k (p.splits i).right, by rw [← Matrix.map_mul, (p.splits i).zero, Matrix.map_zero _ (map_zero _)], fun j => ?_⟩
    obtain ⟨t, l⟩ := (S.prod S).axis_surjective (Sum.rec (fun b => (S.prod S).axis j (.inr b)) fun b => (S.prod S).axis j (.inl b))
    obtain ⟨h, h', a, b, z⟩ := (p.splits i).out t
    refine ⟨_, _, k a, k b, ?_⟩
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), z, Scale.pow, Matrix.diagonal_map (map_zero _)]
    exact congrArg _ (funext fun _ => (map_pow ..).trans (congrArg (· ^ p.c) (by rw [System.scale_axis, System.scale_axis, v, v, flip_tmul, l])))

end Split

end GaussianVarieties.Class
