import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.BoxSum
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.Span

noncomputable section
namespace FormsAsCovers.Summit.Transport.Seeds
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Matrix Finset Grand.Variety
open GaussianFoundations.Laurent.Converse hiding dim
open GaussianFoundations.TestsBoundedBy (even odd)
open Rate.Seed (dim dim_mono dim_nonneg dim_map_le dim_eq_zero dim_le_add)
open Rate.Match (Sections Wild Action)

variable {k F K β : Type} [OpField k] [OpField F] [OpField K] [Consts k F] [Serves k F] (S : Sections k F) (j : k →ₒ K) (α : Wild F K) {ρ : ℕ}

def Matches (R J ℓ : ℕ) (N : Set F) (ε η : ℝ) : Prop := (∃ s ∈ N, 1 - ε ≤ ‖s‖) ∧
  ∀ M : Action S j, M.Steady α J ε → ∀ G : Finset K, #G ≤ ℓ → (∀ g ∈ G, M.IsEnd g) → Nonempty (M.Matching R J N G η (1 / ℓ))

namespace Family
variable (M : Family F K)

structure Fits (z : (Fin ρ → ℕ) → F) : Prop where
  sec (n) : S.sec n ≤ M.sec (0, n, 0)
  mem : S.ξ ∈ M.sec (0, 0, 1)
  lies : Lies ∅ S.ξ
  const (q a) : M.act q q (emb k F a) = ev (j a) • M.act q q 1
  zero : z 0 = 1
  add (a b) : z (a + b) = z a * z b
  mem_z (a) : z a ∈ M.sec (∑ v, a v, 0, 0)
  lies_z (a) : Lies ∅ (z a)

structure IsThin (top : Idx) (J : ℕ) (m ω : ℝ) : Prop where
  size : ∀ q ≤ top, M.len q ≤ m
  near {q r} : q ≤ r → r ≤ top → q.1 = r.1 → M.len q ≤ Mx.rk (M.act q r 1) + ω ∧ M.len r ≤ Mx.rk (M.act q r 1) + ω
  steady {q} : q + (0, 4, J) ≤ top → ∀ {κ : Type} [Fintype κ] (s : κ → F) (c : κ → K), (∀ a, s a ∈ M.sec (0, 4, J)) → IsUnit (∑ a, α.f (s a) * α.c (c a)) →
    M.len q ≤ Mx.rk (∑ a, MulOpposite.op (ev (c a)) • M.act q (q + (0, 4, J)) (s a)) + ω

structure Level (ξ : F) (z : (Fin ρ → ℕ) → F) (B : Set Site) (N : Set F) (R J : ℕ) (q r : Idx) (η : ℝ) extends Sheaf.Means K R where
  lies (b) : Lies B (Λ b)
  Z : Submodule Kᵐᵒᵖ (Bool → Fin (M.n q) → K)
  A : Submodule Kᵐᵒᵖ (Bool → Fin (M.n r) → K)
  onto (b) : M.len q ≤ dim (Z.map (Mx.lin (M.act q q 1) ∘ₗ .proj b)) ⊥ + η
  graph : defect A ≤ η
  mem : ∀ s ∈ N, ∀ l ≤ J, ∀ a, q.1 + ∑ v, a v = r.1 → ∀ c : K, ∀ v ∈ Z, (fun b => Λ b ^ l • (M.act q r (s * ξ ^ l * z a) *ᵥ ev c • v b)) ∈ A

variable {M α} {q r top δ : Idx} {J : ℕ} {m ω : ℝ} {s : F}

theorem IsThin.abs_le (h : M.IsThin α top J m ω) (a : q ≤ r) (b : r ≤ top) (e : q.1 = r.1) : |M.len q - M.len r| ≤ ω := by
  obtain ⟨δ, k⟩ := exists_add_of_le a
  have p := M.isMap k.symm (M.one_mem δ)
  have := p.left ▸ Mx.rk_mul_le_left (M.act r r 1) (M.act q r 1)
  have := p.right ▸ Mx.rk_mul_le_right (M.act q r 1) (M.act q q 1)
  exact abs_sub_le_iff.2 ⟨by linarith [(h.near a b e).1], by linarith [(h.near a b e).2]⟩

theorem pow_mem (h : s ∈ M.sec δ) : ∀ n : ℕ, s ^ n ∈ M.sec (n • δ)
  | 0 => pow_zero s ▸ M.one_mem _
  | n + 1 => by rw [pow_succ', succ_nsmul]; exact M.mul_mem (pow_mem h n) h

theorem isMap_sum {κ : Type} [Fintype κ] {P : κ → Matrix (Fin (M.n r)) (Fin (M.n q)) K} (h : ∀ a, M.IsMap (P a)) (c : κ → K) :
    M.IsMap (∑ a, MulOpposite.op (ev (c a)) • P a) := by
  refine ⟨fun a b => ?_, by simp only [Matrix.mul_sum, Matrix.mul_smul, (h _).left], (Matrix.sum_mul ..).trans (sum_congr rfl fun a _ => ?_)⟩
  · rw [Matrix.sum_apply]; exact (lying K _).sum_mem fun i _ => (lying K _).mul_mem ((h i).lies a b) ((lies_ev _).mono Set.subset_union_right)
  conv_rhs => rw [← (h a).right]
  ext; simp [Matrix.mul_apply, sum_mul, mul_assoc, (((M.lies_one ..).mono M.subset).apart (lies_ev (c a)) disjoint_halves.symm).commute.eq]

end Family

variable {S j α} {M : Family F K} {z : (Fin ρ → ℕ) → F} {q r δ γ top τ : Idx} {s t : F} {μ n R J ℓ I l : ℕ} {B₀ : Set Site} {N : Set F} {ε η θ m ω : ℝ}

theorem dim_img {ι κ : Type} [Fintype ι] [Fintype κ] (P : Matrix ι κ K) : dim (Mx.img P) ⊥ = Mx.rk P := by
  rw [dim, Mx.Rk_img, ENNReal.toReal_ofReal (Mx.rk_nonneg _)]

namespace Box
variable (B : Box M top μ n)

theorem op_pow (h : s ∈ M.sec δ) : ∀ n : ℕ, B.op δ s ^ n = B.op (n • δ) (s ^ n)
  | 0 => by simp [B.op_one]
  | n + 1 => by rw [pow_succ', pow_succ', op_pow h n, B.op_mul (M.pow_mem h n) h (succ_nsmul ..).symm]

theorem commute (a : s ∈ M.sec δ) (l : Lies ∅ s) (b : t ∈ M.sec γ) : Commute (B.op δ s) (B.op γ t) := by
  rw [commute_iff_eq, B.op_mul a b rfl, B.op_mul b a (add_comm ..), (l.apart (Nominal.lies t) (by simp)).commute.eq]

theorem commute_fn (f : ℕ → ℤ) (a : s ∈ M.sec δ) (e : δ.1 = 0) : Commute (B.fn (f ·.1)) (B.op δ s) := (B.fn_op _ a).trans (by simp [e])

variable (h : M.Fits S j z) (big : ¬B₀.Countable) (free : B₀ ⊆ .range odd \ (M.T ∪ B.U))

@[reducible] def action : Action S j where
  T := M.T ∪ B.U
  B := B₀
  large := big
  free := free
  subset := Set.union_subset M.subset (B.free.trans Set.sdiff_subset)
  π n := B.op (0, n, 0)
  add a b := (B.op_add (h.sec _ a) (h.sec _ b)).symm
  mul a b := (B.op_mul (h.sec _ b) (h.sec _ a) (by simp [add_comm])).symm
  const a := B.op_const (h.sec 0 (S.const 0 a)) ((lies_ev _).mono
    (disjoint_halves.mono_right (Set.union_subset M.subset (B.free.trans Set.sdiff_subset))).subset_compl_right) (h.const · a)
  lies a := B.lies_op (h.sec _ a)
  x := B.op (0, 0, 1) S.ξ
  y := B.op (0, 0, 1) 1
  lies_x := by simpa using B.lies_op h.mem h.lies
  lies_y := by simpa using B.lies_op (M.one_mem _) (lying F ∅).one_mem
  commute := B.commute h.mem h.lies (M.one_mem _)
  commute_x a := B.commute h.mem h.lies (h.sec _ a)
  commute_y a := B.commute (M.one_mem _) (lying F ∅).one_mem (h.sec _ a)

include h in
theorem word {d} (a : s ∈ S.sec d) (le : l ≤ J) : s * S.ξ ^ l ∈ M.sec (0, d, J) ∧
    B.op (0, d, 0) s * (B.op (0, 0, 1) S.ξ ^ l * B.op (0, 0, 1) 1 ^ (J - l)) = B.op (0, d, J) (s * S.ξ ^ l) := by
  have e : ((J - l) • (0, 0, 1) + l • (0, 0, 1) + (0, d, 0) : Idx) = (0, d, J) := by simp [le]
  have p := M.pow_mem (M.one_mem (0, 0, 1)) (J - l)
  have q := M.mul_mem p (M.pow_mem h.mem l)
  rw [B.op_pow h.mem, B.op_pow (M.one_mem _), B.op_mul p (M.pow_mem h.mem l) rfl, B.op_mul q (h.sec d a) e]
  simpa only [e, one_pow, mul_one, and_true] using M.mul_mem q (h.sec d a)

theorem steady (thin : M.IsThin α top J m ω) (le : τ + (0, 4, J) ≤ top) (pos : 0 < ∑ q ≤ top, M.len q)
    (small : #(Iic τ) * ω + (#(Iic top) - #(Iic τ)) * m ≤ ε * ∑ q ≤ top, M.len q) : (B.action h big free).Steady α J ε := by
  intro κ _ s i c mem u
  have w a := B.word h (mem a).1 (mem a).2
  have map q := M.isMap_sum (fun a => M.isMap (q := q) rfl (w a).1) c
  have off a : Lies (M.T ∪ B.U)ᶜ (ev (c a)) := (lies_ev _).mono (disjoint_halves.mono_right (B.action h big free).subset).subset_compl_right
  have one := B.le_norm_shift map le
  rw [← B.eq_shift (x := ∑ a, B.op (0, 4, J) (s a * S.ξ ^ i a) * ev (c a)) map (fun q l m => by
    simp only [sum_mul, RescalingMatrices.part_sum, sum_mulVec, mul_assoc (B.op ..), B.part_op (w _).1 rfl l, B.part_left (off _)]
    exact sum_congr rfl fun _ _ => by ext; simp [mulVec, dotProduct, mul_assoc])
    fun r _ n m => by simp only [sum_mul, RescalingMatrices.part_sum, mul_assoc, op, B.part_shift_zero n, sum_const_zero]] at one
  have two := sum_le_sum fun q (k : q ∈ Iic τ) => thin.steady ((add_le_add (mem_Iic.1 k) le_rfl).trans le) _ c (w · |>.1) u
  have three := sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.2 (le_self_add.trans le)) fun q k _ => sub_nonneg.2 (thin.size q (mem_Iic.1 k))
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, (w _).2] at two three ⊢
  exact le_of_mul_le_mul_left (by linarith) pos

@[reducible] def graded : Graded K (top.1 + 1) ρ where
  e := B.fn.comp (.pi fun q => Pi.evalRingHom _ q.1)
  z a := B.op (∑ v, a v, 0, 0) (z a)
  total := B.ext fun q l m => by rw [← map_sum, RingHom.comp_apply, B.part_fn _ l]; simp [Pi.single_apply, l.1]
  zero := by simpa [h.zero] using! B.op_one
  add a b := by rw [h.add]; exact (B.op_mul (h.mem_z b) (h.mem_z a) (by simp [sum_add_distrib, add_comm])).symm
  shift f a := B.fn_op _ (h.mem_z a)

include h big free in
set_option maxHeartbeats 1000000 in
theorem exists_grown [Algebra ℚ K] (β : Type) [Fintype β] [DecidableEq β] [Nonempty β] (four : Matches S j α R J ℓ N ε η) (sub : N ⊆ S.sec 1)
    (st : (B.action h big free).Steady α J ε) (pos : 0 < η) (small : η ≤ 1 / 4) (εη : 2 * ε ≤ η) {t : ℕ} (lt : top.1 < 2 ^ t)
    (many : (((ρ + 1) * t + 1) ^ 2 : ℝ) ≤ η ^ 3 * ℓ) {w₁ w₂ : Finset ℕ} (l₁ : w₁ ⊆ range (top.1 + 1)) (l₂ : w₂ ⊆ range (top.1 + 1)) (n₁ : w₁.Nonempty) (n₂ : w₂.Nonempty) :
    ∃ (L : Sheaf.Means K R) (E : β → β → K), (∀ b, Lies B₀ (L.Λ b)) ∧ (∀ a b, Lies B₀ (E a b) ∧ ‖E a b‖ = (Fintype.card β : ℝ)⁻¹ ∧ ∀ c, Commute (E a b) (L.Λ c)) ∧
      (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧ ∃ i ∈ w₁, ∃ i' ∈ w₂, ∃ Z A : Submodule Kᵐᵒᵖ (Bool → K), (∀ a b, ∀ v ∈ Z, E a b • v ∈ Z) ∧
      (∀ a b, ∀ v ∈ A, E a b • v ∈ A) ∧ (∀ b, #w₁ * dim (left K ((B.graded h).pr i)).range (Z.map (.proj b)) ≤ 18 * η) ∧ #w₂ * (dim A ⊥ - ‖(B.graded h).pr i'‖) ≤ 18 * η ∧
      #w₂ * dim (left K ((B.graded h).pr i')).range (A.map (.proj true)) ≤ 18 * η ∧
      ∀ s ∈ N, ∀ l ≤ J, ∀ a, i + ∑ v, a v = i' → ∀ c : K, ∀ v ∈ Z, (fun b => L.Λ b ^ l * (B.op (∑ v, a v, 1, J) (s * S.ξ ^ l * z a) * (ev c * v b))) ∈ A := by
  classical
  let G := B.graded h
  have com {δ s} (m : s ∈ M.sec δ) (e : δ.1 = 0) a : Commute (G.word a) (B.op δ s) :=
    (B.commute (h.mem_z _) (h.lies_z _) m).mul_left (B.commute_fn (fun i => (2 ^ i) ^ a none) m e)
  have oz a : Lies (M.T ∪ B.U) (G.z a) := by simpa using B.lies_op (h.mem_z a) (h.lies_z a)
  have card : ((ρ + 1) * t + 1 : ℝ) ≤ ℓ := (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) two_ne_zero).trans
    (many.trans (mul_le_of_le_one_left (by simp) (pow_le_one₀ pos.le (by linarith))))
  obtain ⟨X⟩ := four.2 _ st (univ.image fun p : Option (Fin ρ) × Fin t => G.word (Pi.single p.1 (2 ^ p.2.1))) (card_image_le.trans (by norm_cast at card; simp; omega))
    (forall_mem_image.2 fun _ _ => ⟨(lying K _).mul_mem (oz _) (B.lies_fn _), com h.mem rfl _, com (M.one_mem _) rfl _, fun m => com (h.sec _ m) rfl _⟩)
  obtain ⟨⟨Y, cY, oΛ⟩, Y', cY', oX⟩ := And.intro (exists_lies X.Λ) (Site.exists_large (eventually_on X.X))
  let C := B₀ \ (Y ∪ Y')
  have odd := (B.action h big free).subset
  have halves := Set.disjoint_left.1 (disjoint_halves)
  have old {c x : K} (l : Lies (.range even ∪ B₀) c) (o : Lies (M.T ∪ B.U) x) : Commute c x := (l.apart o (Set.disjoint_left.2 fun _ a b =>
    a.elim (halves · (odd b)) fun a => (free a).2 b)).commute
  have new {c : K} (l : Lies B₀ c) {δ s} (m : s ∈ M.sec δ) : Commute c (B.op δ s) := (l.apart (B.lies_op m (Nominal.lies s)) (Set.disjoint_left.2 fun _ a b =>
    b.elim (free a).2 fun b => halves (Set.image_subset_range _ _ b) (free a).1)).commute
  have mean {c : K} (l : Lies C c) b : Commute c (X.Λ b) := (l.apart (oΛ.apply b) (Set.disjoint_left.2 fun _ a b => a.2 (.inl b))).commute
  let W := {n : Bool → K | ∃ s ∈ N, ∃ l ≤ J, ∃ c, Lies (.range even ∪ C) c ∧ (fun b => X.Λ b ^ l * B.op (0, 1, J) (s * S.ξ ^ l) * c) = n}
  have up : Set.range even ∪ C ⊆ .range even ∪ B₀ := Set.union_subset_union_right _ Set.sdiff_subset
  obtain ⟨s₀, m₀, unit⟩ := four.1
  obtain ⟨i, a, i', b, Z, Z₂, A, first, last, full, into, mem⟩ := G.grows (N := W) (X := mod X.X) (k := (ρ + 1) * t + 1) l₁ l₂ n₁ n₂ pos small lt (by positivity) (by simp) (by
      rintro _ ⟨s, m, l, le, c, o, rfl⟩ b
      have w := (B.word h (sub m) le).1
      have k {x} (p : Lies (M.T ∪ B.U) x) (q : Commute x (B.op (0, 1, J) (s * S.ξ ^ l))) :=
        (((old ((X.lies b).mono Set.subset_union_right) p).pow_left l).mul_left q.symm).mul_left (old (o.mono up) p)
      exact ⟨fun f => k (B.lies_fn _) (B.commute_fn f w rfl), fun a => k (oz a) (B.commute (h.mem_z a) (h.lies_z a) w)⟩)
    ⟨s₀, m₀, 0, J.zero_le, 1, (lying K _).one_mem, rfl⟩ (by
      have := st.le_norm (by simp) (sub m₀) le_rfl
      rw [← (B.word h (sub m₀) J.zero_le).2]; simp only [pow_zero, one_mul, mul_one]; exact le_trans (by linarith) this)
    (fun b => (X.onto b).trans <| (Grand.Transport.toReal_Rk_mod _).ge.trans <| le_trans (dim_mono (fun x m => by
      obtain ⟨y, k, rfl⟩ := Lin.Sub.mem_map.1 (mem_mod.1 m); exact ⟨_, ⟨y, k, rfl⟩, by ext; simp⟩) le_rfl) (dim_map_le (f := .pi fun _ : Unit => .id) bot_le _))
    ((Grand.Transport.toReal_Rk_mod _).trans_le X.graph) (by
      rintro _ ⟨s, m, l, le, c, o, rfl⟩ x k
      have := Grand.Transport.spread_le_iff.1 (le_refl (Grand.Transport.spread (fun (t : F × ℕ) b =>
        toOp K (B.op (0, 1, 0) t.1 * ((X.Λ b * B.op (0, 0, 1) S.ξ) ^ t.2 * B.op (0, 0, 1) 1 ^ (J - t.2)))) (N ×ˢ Set.Iic J) X.X)) (s, l) ⟨m, le⟩ _
        (Op.apply_mem (On.indep_compl (Lies.inter (x := X.X) X.on oX) (Op.lies_iff.1 ((toOp K).lies_iff.2 (o.mono fun _ a b =>
          a.elim (halves · b.1) (·.2 (.inr b.2)))))) k)
      refine mem_mod.2 (Eq.subst (motive := (· ∈ _)) (funext fun b => ?_) this)
      change B.op _ s * ((X.Λ b * _) ^ l * _) * (c * x b) = _ * _ * c * x b
      rw [(new (X.lies b) h.mem).mul_pow, mul_assoc (_ ^ l), ← ((new (X.lies b) (h.sec 1 (sub m))).pow_left l).left_comm, (B.word h (sub m) le).2, ← mul_assoc])
    (fun v s l => by
      have := X.keeps _ (mem_image_of_mem _ (mem_univ (v, ⟨s, l⟩)))
      refine le_trans ?_ (this.trans ((div_le_div_iff₀ (card.trans_lt' (by positivity)) (by positivity)).2 (by linarith)))
      rw [exc, ← Grand.Transport.toReal_Rk_mod, ← Grand.Transport.toReal_Rk_mod, ← dim, ← dim, ← dim_eq_sub fun _ m => le_sup_right (b := X.X) m]
      exact dim_mono (Submodule.map_le_iff_le_comap.2 fun x m => le_sup_left (b := X.X) (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)) le_rfl)
  obtain ⟨E, mul, -, rank⟩ := exists_matrix_units K β
  obtain ⟨g, U, le, -, o⟩ := exists_on E (B := C) fun c => big (c.of_sdiff (cY.union cY'))
  replace o a b : Lies C (g • E a b) := ((o.apply a).apply b).mono le
  let Z' := ⨅ n ∈ W, ⨅ (a) (_ : i + ∑ v, a v = i'), A.comap (both n ∘ₗ left _ (G.z a))
  have iff {x} : x ∈ Z' ↔ ∀ n ∈ W, ∀ a, i + ∑ v, a v = i' → n * G.z a • x ∈ A := by simp only [Z', Submodule.mem_iInf]; rfl
  refine ⟨X.toMeans, (g • E · ·), X.lies, fun a b => ⟨(o a b).mono Set.sdiff_subset, by simp [rank], mean (o a b)⟩, by simp [← smul_mul', mul], i, a, i', b, Z',
    ⨅ c : lying K C, A.comap (left _ c.1), fun a b v m => iff.2 ?_, fun a b v m => (Submodule.mem_iInf _).2 fun c => ?_, fun b => le_trans ?_ (first b), le_trans ?_ last, le_trans ?_ full,
    fun s m l le a e c v k => (Submodule.mem_iInf _).2 fun d => ?_⟩
  · rintro _ ⟨s, k, l, le, c, p, rfl⟩ u e
    convert iff.1 m _ ⟨s, k, l, le, _, (lying K _).mul_mem p ((o a b).mono Set.subset_union_right), rfl⟩ u e using 1
    ext; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, (old ((o a b).mono (Set.subset_union_right.trans up)) (oz u)).left_comm]
  · simpa [mul_smul] using (Submodule.mem_iInf _).1 m (c * ⟨_, o a b⟩)
  · gcongr; exact fun x m => iff.2 fun n k a e => into n k _ (mem a e x m)
  · gcongr; exact fun x m => by simpa using (Submodule.mem_iInf _).1 m 1
  · gcongr
    rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
    refine ⟨(fun b => X.Λ b ^ 0 * B.op (0, 1, J) (s₀ * S.ξ ^ 0) * 1) * x, (Submodule.mem_iInf _).2 fun d => Eq.subst (motive := (· ∈ A)) (funext fun b => ?_)
      (into _ ⟨s₀, m₀, 0, J.zero_le, d, Lies.mono d.2 Set.subset_union_right, rfl⟩ x m), rfl⟩
    simpa [mul_assoc] using ((new (Lies.mono d.2 Set.sdiff_subset) (B.word h (sub m₀) J.zero_le).1).left_comm (x b)).symm
  refine Eq.subst (motive := (· ∈ A)) (funext fun b => ?_) (iff.1 k _ ⟨s, m, l, le, _,
    (lying K _).mul_mem (Lies.mono d.2 Set.subset_union_right) ((lies_ev c).mono Set.subset_union_left), rfl⟩ a e)
  have w := (B.word h (sub m) le).1
  change _ * _ * (d * ev c) * (G.z a * v b) = d * (_ * (B.op _ _ * _))
  rw [← B.op_mul (γ := (∑ v, a v, 1, J)) (h.mem_z a) w (by simp)]
  simp only [mul_assoc]
  rw [(old ((lies_ev c).mono Set.subset_union_left) (oz a)).left_comm, ((mean d.2 b).pow_right l).left_comm, (new (Lies.mono d.2 Set.sdiff_subset) w).left_comm]

end Box
end FormsAsCovers.Summit.Transport.Seeds
