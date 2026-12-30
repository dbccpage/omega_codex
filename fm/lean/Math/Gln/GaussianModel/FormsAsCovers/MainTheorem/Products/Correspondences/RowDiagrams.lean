import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.SumToRows

noncomputable section

namespace FormsAsCovers.Summit.Products.Roofs

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Matrix Finset Grand.Variety Transport.Seeds
open GaussianFoundations.Laurent.Converse hiding dim
open GaussianFoundations.TestsBoundedBy (even odd)
open Rate.Seed (dim dim_mono dim_nonneg dim_map_le dim_eq_zero dim_le_add dim_inf dim_map)
open Rate.Match (Sections Wild Action)

variable {k F K ι κ : Type} [OpField k] [OpField F] [OpField K] [Consts k F] [Serves k F] [Fintype κ] {S : Sections k F} {j : k →ₒ K} {α : Wild F K}
  {M : Family F K} {δ top τ q r : Idx} {μ n R J ℓ I C L i i' : ℕ} {B₀ : Set Site} {N : Set F} {ε η θ m ω : ℝ} {x : K} {s : F}

theorem dim_iInf_le {V : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ V] (X : Submodule Kᵐᵒᵖ V) (Y : κ → Submodule Kᵐᵒᵖ V) :
    dim X (⨅ i, Y i) ≤ ∑ i, dim X (Y i) := by
  rw [← inf_univ_eq_iInf]
  induction (univ : Finset κ) using Finset.cons_induction with
  | empty => exact (dim_eq_zero le_top).le
  | cons a s _ ih => rw [inf_cons, sum_cons, dim_inf]; exact add_le_add le_rfl ((dim_mono inf_le_left le_rfl).trans ih)

variable (M) in
structure Join (i i' : ℕ) where
  P (q r : Idx) : Matrix (Fin (M.n r)) (Fin (M.n q)) K
  lies (b x y) : Lies M.T (P (i, b) (i', b) x y)
  right (b) : P (i, b) (i', b) * M.act (i, b) (i, b) 1 = P (i, b) (i', b)
  comm {b δ s} : s ∈ M.sec (0, δ) → P (i, b + δ) (i', b + δ) * M.act (i, b) (i, b + δ) s = M.act (i', b) (i', b + δ) s * P (i, b) (i', b)

namespace Join

variable (g : Join M i i') (B : Box M top μ n)

theorem isMap (b) : M.IsMap (g.P (i, b) (i', b)) :=
  ⟨fun x y => (g.lies b x y).mono Set.subset_union_left, (g.comm (b := b) (δ := 0) (M.one_mem _)).symm.trans (g.right b), g.right b⟩

def op : K := ∑ b ≤ top.2, B.Z.of (i, b) (i', b) (g.P _ _)

theorem part_other (h : q.1 ≠ i') (m) : B.Z.part q m (g.op B * x) = 0 := by
  rw [op, sum_mul, RescalingMatrices.part_sum]; exact sum_eq_zero fun _ _ => B.part_other (fun e => h (congrArg Prod.fst e)) m

theorem lies_op : Lies (M.T ∪ B.U) (g.op B) := (lying K _).sum_mem fun b _ => (B.lies_of (S := ∅) fun x y => (g.lies b x y).mono Set.subset_union_left).mono (by simp)

variable (l : i ≤ top.1) (l' : i' ≤ top.1)
include l l'

theorem part_op {b} (k : b ≤ top.2) (m) : B.Z.part (i', b) m (g.op B * x) = g.P (i, b) (i', b) *ᵥ B.Z.part (i, b) m x := by
  rw [op, sum_mul, RescalingMatrices.part_sum, sum_eq_single_of_mem b (mem_Iic.2 k) fun r _ n => B.part_other (by simpa using n.symm) m, B.part_of ⟨l, k⟩ ⟨l', k⟩ (g.isMap b)]

theorem commute {δ} (h : s ∈ M.sec (0, δ)) : Commute (g.op B) (B.op (0, δ) s) := B.ext <| by
  rintro ⟨u, b⟩ k m
  simp only [mul_assoc]
  by_cases e : ∃ c, c + δ = b
  · obtain ⟨c, rfl⟩ := e
    rw [B.part_op (q := (u, c)) (r := (u, c + δ)) h rfl k]
    obtain rfl | n := eq_or_ne u i'
    · rw [g.part_op B l l' k.2, g.part_op B l l' (le_self_add.trans k.2), B.part_op (q := (i, c)) (r := (i, c + δ)) h rfl ⟨l, k.2⟩, mulVec_mulVec, mulVec_mulVec, g.comm h]
    · rw [g.part_other B n, g.part_other B n, mulVec_zero]
  have z u x : B.Z.part (u, b) m (B.op (0, δ) s * x) = 0 := B.part_shift_zero (fun q k => e ⟨q.2, congrArg Prod.snd k⟩) m
  obtain rfl | n := eq_or_ne u i'
  · rw [g.part_op B l l' k.2, z, z, mulVec_zero]
  · rw [g.part_other B n, z]

theorem push {E : Fin μ × Iic (0, C, L) → K} (o : ∀ b, Lies (M.T ∪ .range even)ᶜ (E b)) (le : (C, L) ≤ top.2) (u) :
    B.push _ E (i', 0, 0) u (g.op B * x) = g.P _ _ *ᵥ B.push _ E (i, 0, 0) u x := by
  simp only [Box.push, LinearMap.coe_mk, AddHom.coe_mk, mulVec_sum]
  refine sum_congr rfl fun b _ => ?_
  obtain ⟨z, k⟩ := mem_Iic.1 b.2.2
  obtain ⟨δ, e⟩ := exists_add_of_le k
  suffices ∀ q r q' r', q = (i, b.2.1.2) → r = (i, b.2.1.2 + δ) → q' = (i', b.2.1.2) → r' = (i', b.2.1.2 + δ) →
      E b • B.Z.γ u • (M.act q' r' 1 *ᵥ B.Z.part q' b.1 (g.op B * x)) = g.P r r' *ᵥ E b • B.Z.γ u • (M.act q r 1 *ᵥ B.Z.part q b.1 x) from
    this _ _ _ _ (Prod.ext (by simpa using z) rfl) (Prod.ext (zero_add i) e) (Prod.ext (by simpa using z) rfl) (Prod.ext (zero_add i') e)
  rintro _ _ _ _ rfl rfl rfl rfl
  rw [g.part_op B l l' (k.trans le), mulVec_left fun x y => ((g.isMap _).lies x y).apart (o b) disjoint_compl_right, mulVec_left (B.apart (g.isMap _) (B.Z.lies_γ u).1),
    mulVec_mulVec, mulVec_mulVec, g.comm (M.one_mem _)]

end Join

variable [Algebra ℚ K] (h : M.Fits S j fun _ : Fin 0 → ℕ => 1) (big : ¬B₀.Countable) (four : Matches S j α R J ℓ N ε η) (sub : N ⊆ S.sec 1) (εη : 2 * ε ≤ η)
  (many : Fintype.card κ ≤ ℓ ∧ Fintype.card κ * (1 / ℓ) ≤ η) {src tgt : κ → ℕ} (g : ∀ a, Join M (src a) (tgt a))

include big four sub εη many in
set_option maxHeartbeats 1000000 in
theorem exists_grown (B : Box M top μ n) (free : B₀ ⊆ .range odd \ (M.T ∪ B.U)) (β : Type) [Fintype β] [DecidableEq β] [Nonempty β]
    (st : (B.action h big free).Steady α J ε) (l₁ : ∀ a, src a ≤ top.1) (l₂ : ∀ a, tgt a ≤ top.1) :
    ∃ (L : Sheaf.Means K R) (E : β → β → K), (∀ b, Lies B₀ (L.Λ b)) ∧ (∀ a b, Lies B₀ (E a b) ∧ ‖E a b‖ = (Fintype.card β : ℝ)⁻¹ ∧ ∀ c, Commute (E a b) (L.Λ c)) ∧
      (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧ ∃ Z A : Submodule Kᵐᵒᵖ (Bool → K), (∀ a b, ∀ v ∈ Z, E a b • v ∈ Z) ∧
      (∀ a b, ∀ v ∈ A, E a b • v ∈ A) ∧ (∀ b, dim ⊤ (Z.map (.proj b)) ≤ 2 * η) ∧ defect A ≤ 3 * η ∧
      ∀ a, ∀ s ∈ N, ∀ l ≤ J, ∀ c : K, ∀ v ∈ Z, (fun b => L.Λ b ^ l * (B.op (0, 1, J) (s * S.ξ ^ l) * (ev c * ((g a).op B * v b)))) ∈ A := by
  classical
  have com a {δ s} := (g a).commute (δ := δ) (s := s) B (l₁ a) (l₂ a)
  obtain ⟨X⟩ := four.2 _ st (univ.image fun a => (g a).op B) (card_image_le.trans many.1)
    (forall_mem_image.2 fun a _ => ⟨(g a).lies_op B, com a h.mem, com a (M.one_mem _), fun m => com a (h.sec _ m)⟩)
  obtain ⟨⟨Y, cY, oΛ⟩, Y', cY', oX⟩ := And.intro (exists_lies X.Λ) (Site.exists_large (eventually_on X.X))
  let C := B₀ \ (Y ∪ Y')
  have halves := Set.disjoint_left.1 (disjoint_halves)
  have new {c : K} (l : Lies B₀ c) {δ s} (m : s ∈ M.sec δ) : Commute c (B.op δ s) := (l.apart (B.lies_op m (Nominal.lies s)) (Set.disjoint_left.2 fun _ a b =>
    b.elim (free a).2 fun b => halves (Set.image_subset_range _ _ b) (free a).1)).commute
  have mean {c : K} (l : Lies C c) b : Commute c (X.Λ b) := (l.apart (oΛ.apply b) (Set.disjoint_left.2 fun _ a b => a.2 (.inl b))).commute
  have keep {c : K} (o : Lies (.range even ∪ C) c) {x} (k : x ∈ mod X.X) : c • x ∈ mod X.X :=
    Op.apply_mem (On.indep_compl (Lies.inter (x := X.X) X.on oX) (Op.lies_iff.1 ((toOp K).lies_iff.2 (o.mono fun _ a b => a.elim (halves · b.1) (·.2 (.inr b.2)))))) k
  let A₀ := Grand.Transport.spread (fun (t : F × ℕ) b =>
    toOp K (B.op (0, 1, 0) t.1 * ((X.Λ b * B.op (0, 0, 1) S.ξ) ^ t.2 * B.op (0, 0, 1) 1 ^ (J - t.2)))) (N ×ˢ Set.Iic J) X.X
  let A := ⨅ c : lying K C, (mod A₀).comap (left _ c.1)
  have into {s l} (m : s ∈ N) (le : l ≤ J) {x} (k : x ∈ mod X.X) : (fun b => X.Λ b ^ l * (B.op (0, 1, J) (s * S.ξ ^ l) * x b)) ∈ A := (Submodule.mem_iInf _).2 fun c => by
    refine mem_mod.2 (Eq.subst (motive := (· ∈ _)) (funext fun b => ?_)
      (Grand.Transport.spread_le_iff.1 (le_refl A₀) (s, l) ⟨m, le⟩ _ (keep (Lies.mono c.2 Set.subset_union_right) k)))
    change B.op _ s * ((X.Λ b * _) ^ l * _) * (c * x b) = c * (_ * (_ * x b))
    rw [(new (X.lies b) h.mem).mul_pow, mul_assoc (_ ^ l), ← ((new (X.lies b) (h.sec 1 (sub m))).pow_left l).left_comm, (B.word h (sub m) le).2, mul_assoc,
      ((mean c.2 b).pow_right l).left_comm, (new (Lies.mono c.2 Set.sdiff_subset) (B.word h (sub m) le).1).left_comm]
  have onto b : 1 - η ≤ dim ((mod X.X).map (.proj b)) ⊥ := (X.onto b).trans <| (Grand.Transport.toReal_Rk_mod _).ge.trans <| le_trans (dim_mono (fun x m => by
    obtain ⟨y, k, rfl⟩ := Lin.Sub.mem_map.1 (mem_mod.1 m); exact ⟨_, ⟨y, k, rfl⟩, by ext; simp⟩) le_rfl) (dim_map_le (f := .pi fun _ : Unit => .id) bot_le _)
  obtain ⟨E, mul, -, rank⟩ := exists_matrix_units K β
  obtain ⟨γ, U, le, -, o⟩ := exists_on E (B := C) fun c => big (c.of_sdiff (cY.union cY'))
  replace o a b : Lies C (γ • E a b) := ((o.apply a).apply b).mono le
  let Z := mod X.X ⊓ ⨅ a, (mod X.X).comap (left _ ((g a).op B))
  have near : dim (mod X.X) Z ≤ η := by
    refine (Rate.Seed.dim_self_inf.trans_le (dim_iInf_le ..)).trans ((sum_le_card_nsmul _ _ (1 / ℓ : ℝ) fun a _ => ?_).trans ((nsmul_eq_mul ..).trans_le many.2))
    refine le_trans ?_ (X.keeps _ (mem_image_of_mem _ (mem_univ a)))
    rw [← dim_map, exc, ← Grand.Transport.toReal_Rk_mod, ← Grand.Transport.toReal_Rk_mod, ← dim, ← dim, ← dim_eq_sub fun _ m => le_sup_right (b := X.X) m]
    exact dim_mono (Submodule.map_le_iff_le_comap.2 fun x m => le_sup_left (b := X.X) (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)) le_rfl
  refine ⟨X.toMeans, (γ • E · ·), X.lies, fun a b => ⟨(o a b).mono Set.sdiff_subset, by simp [rank], mean (o a b)⟩, by simp [← smul_mul', mul], Z, A,
    fun a b v m => ⟨keep ((o a b).mono Set.subset_union_right) m.1, (Submodule.mem_iInf _).2 fun c => ?_⟩, fun a b v m => (Submodule.mem_iInf _).2 fun c => ?_, fun b => ?_, ?_,
    fun a s m l le c v k => into m le (keep ((lies_ev c).mono Set.subset_union_left) ((Submodule.mem_iInf _).1 k.2 a))⟩
  · exact Eq.subst (motive := (· ∈ mod X.X)) (funext fun u => ((o a b).apart ((g c).lies_op B) (Set.disjoint_left.2 fun _ m => (free m.1).2)).commute.left_comm (v u))
      (keep ((o a b).mono Set.subset_union_right) ((Submodule.mem_iInf _).1 m.2 c))
  · simpa [mul_smul] using (Submodule.mem_iInf _).1 m (c * ⟨_, o a b⟩)
  · have := dim_le_add ((mod X.X).map (.proj b)) (Z.map (.proj b)) ⊥
    grw [sup_bot_eq, dim_map_le (Submodule.le_comap_map _ Z), near] at this
    rw [dim_eq_sub le_top, dim_top]; linarith [onto b]
  obtain ⟨s₀, m₀, unit⟩ := four.1
  have one : dim A ⊥ ≤ 1 + η := le_trans (dim_mono (fun x m => by simpa using (Submodule.mem_iInf _).1 m 1) le_rfl) ((Grand.Transport.toReal_Rk_mod A₀).trans_le X.graph)
  have two : 1 - η ≤ ‖B.op (0, 1, J) (s₀ * S.ξ ^ 0)‖ := by
    rw [← (B.word h (sub m₀) J.zero_le).2, pow_zero, one_mul]; exact le_trans (by linarith) (st.le_norm (by simp) (sub m₀) le_rfl)
  have three := Rate.Seed.dim_sup_map (g := left K (B.op (0, 1, J) (s₀ * S.ξ ^ 0))) (Y := ⊥) bot_le (le_top (a := (mod X.X).map (.proj true))) le_sup_left
  have last : dim (((mod X.X).map (.proj true)).map (left K (B.op (0, 1, J) (s₀ * S.ξ ^ 0)))) ⊥ ≤ dim (A.map (.proj true)) ⊥ :=
    dim_mono (by rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩; exact ⟨_, into m₀ J.zero_le m, by simp⟩) le_rfl
  rw [sup_of_le_right (Submodule.map_mono le_top), Submodule.map_top, dim_range, dim_top] at three
  rw [defect_eq]; linarith [onto true]

variable (M) in
structure Level (ξ : F) (B : Set Site) (N : Set F) (R J I : ℕ) (q r : ℕ → Idx) (η : ℝ) extends Sheaf.Means K R where
  lies (b) : Lies B (Λ b)
  Z (i : ℕ) : Submodule Kᵐᵒᵖ (Bool → Fin (M.n (q i)) → K)
  A (i : ℕ) : Submodule Kᵐᵒᵖ (Bool → Fin (M.n (r i)) → K)
  onto : ∀ i ≤ I, ∀ b, M.len (q i) ≤ dim ((Z i).map (Mx.lin (M.act (q i) (q i) 1) ∘ₗ .proj b)) ⊥ + η
  graph : ∀ i ≤ I, dim (A i) ⊥ ≤ M.len (r i) + η
  mem (a : κ) : ∀ s ∈ N, ∀ l ≤ J, ∀ c : K, ∀ v ∈ Z (src a),
    (fun b => Λ b ^ l • (M.act (q (tgt a)) (r (tgt a)) (s * ξ ^ l) *ᵥ ev c • ((g a).P (q (src a)) (q (tgt a)) *ᵥ v b))) ∈ A (tgt a)

include h big four sub εη many in
set_option maxHeartbeats 2000000 in
theorem nonempty_level (free : B₀ ⊆ .range odd \ M.T) (two : 2 ≤ R) (thin : M.IsThin α (I, C + 4, L + J) J m (θ * m)) (m0 : 0 < m) (θ0 : 0 ≤ θ) (pos : 0 < η)
    (small : η ≤ 1 / 4) (θε : 2 * θ ≤ ε * η) (wide : ((C + 5) * (L + J + 1) : ℝ) ≤ (1 + θ) * ((C + 1) * (L + 1))) (l₁ : ∀ a, src a ≤ I) (l₂ : ∀ a, tgt a ≤ I) :
    Nonempty (Level M g S.ξ B₀ N R J I (fun i => (0, C, L) + (i, 0, 0)) (fun i => (0, C, L) + (i, 1, J)) (12 * ((I + 1) * (η * m)))) := by
  have θη : θ ≤ η := by nlinarith
  have ε0 : 0 ≤ ε := by nlinarith
  have θm : θ * m ≤ η * m := by gcongr
  have ηm := mul_pos pos m0
  have Im := mul_nonneg I.cast_nonneg ηm.le
  obtain ⟨b, b1, eb⟩ : ∃ b : ℝ, 1 ≤ b ∧ (C + 1) * (L + 1) = b := ⟨_, by norm_cast; nlinarith [Nat.zero_le (C * L)], rfl⟩
  have card (i : ℕ) : (#(Iic (i, C, L)) : ℝ) = (i + 1) * b := by simp [card_Iic_prod, eb]
  replace wide : (#(Iic (C + 4, L + J)) : ℝ) ≤ (1 + θ) * b := le_trans (le_of_eq (by simp [card_Iic_prod]; left; ring)) (eb ▸ wide)
  have card' : (#(Iic (I, C + 4, L + J)) : ℝ) ≤ (I + 1) * ((1 + θ) * b) := by rw [card_Iic_prod, Nat.card_Iic]; push_cast; gcongr
  have le {i} (l : i ≤ I) : (0, C, L) + (i, 0, 0) ≤ (I, C + 4, L + J) := by simpa
  have le' {i} (l : i ≤ I) : (0, C, L) + (i, 1, J) ≤ (I, C + 4, L + J) := by simpa
  obtain low | high := le_or_gt (∑ q ≤ (I, C + 4, L + J), M.len q) (η * ((I + 1) * b * m))
  · refine ⟨⟨(cond · 1 2), (cond · {1} {2}), by simp, by simp; omega, by simp [map_ofNat]⟩, Bool.rec (ofNat_mem (lying K _) 2) (lying K _).one_mem, fun _ => ⊥, fun _ => ⊥,
      fun i l _ => ?_, fun _ _ => (dim_eq_zero le_rfl).trans_le (add_nonneg (Mx.rk_nonneg _) (by positivity)), by simp [← Pi.zero_def]⟩
    obtain ⟨q, k, e⟩ := exists_typical (w := {i} ×ˢ Iic (C, L)) (fun q m => by simp [Prod.le_def] at m ⊢; grind) (by simp) (fun _ => Mx.rk_nonneg _) low
    rw [mem_product, mem_singleton, mem_Iic] at k
    rw [show (#({i} ×ˢ Iic (C, L)) : ℝ) = b by simp [card_Iic_prod, eb]] at e
    have a : M.len q ≤ (I + 1) * (η * m) := le_of_mul_le_mul_left (e.trans_eq (by ring)) (by positivity)
    have := (abs_le.1 (thin.abs_le (q := q) ⟨by simp [k.1], k.2⟩ (le l) (by simp [k.1]))).1
    grw [← dim_nonneg]; linarith
  have size : ∑ q ≤ (I, C + 4, L + J), M.len q + η * m ≤ 2 * ((I + 1) * b * m) := by
    grw [sum_le_card_nsmul _ _ _ fun q k => thin.size q (mem_Iic.1 k), nsmul_eq_mul, card', θη, small]
    nlinarith [mul_nonneg I.cast_nonneg (mul_nonneg (zero_le_one.trans b1) m0.le), mul_le_mul_of_nonneg_right b1 m0.le]
  have s0 := lt_trans (by positivity) high (a := 0)
  obtain ⟨μ, μ0, μs, μη⟩ : ∃ μ : ℕ, 0 < μ ∧ 1 ≤ μ * ∑ q ≤ (I, C + 4, L + J), M.len q ∧ 1 ≤ μ * (η * m) := ((Filter.eventually_gt_atTop 0).and
    (((tendsto_natCast_atTop_atTop.atTop_mul_const s0).eventually_ge_atTop 1).and ((tendsto_natCast_atTop_atTop.atTop_mul_const ηm).eventually_ge_atTop 1))).exists
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, μ * ∑ q ≤ (I, C + 4, L + J), M.len q ≤ n ∧ n ≤ μ * (∑ q ≤ (I, C + 4, L + J), M.len q + η * m) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
  obtain ⟨U, UB, cU, ⟨A⟩⟩ := exists_rescalingMatrices (p := fun q => M.act q q 1) (fun q => (M.isMap (add_zero q) (M.one_mem 0)).left) M.lies_one big
    (Set.disjoint_right.2 fun _ m => (free m).2) μs lo
  obtain ⟨B, rfl⟩ : ∃ B : Box M (I, C + 4, L + J) μ n, B.U = U := ⟨⟨U, UB.trans free, A⟩, rfl⟩
  have free' : B₀ \ B.U ⊆ .range odd \ (M.T ∪ B.U) := by rw [← Set.sdiff_sdiff]; gcongr
  have o : Fin μ × Iic (0, C, L) := (⟨0, μ0⟩, ⟨_, mem_Iic.2 le_rfl⟩)
  have : Nonempty _ := ⟨o⟩
  obtain ⟨Λ, E, oΛ, oE, mul, Z, A, kZ, kA, first, last, mem⟩ := exists_grown h (fun c => big (c.of_sdiff cU)) four sub εη many g B free' (Fin μ × Iic (0, C, L))
    (B.steady (τ := (I, C, L)) h _ _ thin (by simp) s0 (by
      grw [card, card', ← high]; nlinarith [mul_le_mul_of_nonneg_right θε (show 0 ≤ (I + 1) * b * m by positivity)])) l₁ l₂
  have old {c : K} (l : Lies (B₀ \ B.U) c) : Lies (M.T ∪ B.U)ᶜ c := l.mono fun _ m => (free' m).2
  have const (c : K) : Lies (M.T ∪ B.U)ᶜ (ev c) := (lies_ev c).mono (disjoint_halves.mono_right (Set.union_subset M.subset (B.free.trans Set.sdiff_subset))).subset_compl_right
  have off a : Lies (M.T ∪ .range even)ᶜ (E a o) := (oE a o).1.mono fun _ m => not_or.2 ⟨(free m.1).2, Set.disjoint_right.1 disjoint_halves (free m.1).1⟩
  have fix δ l x : B.push _ (E · o) δ l (E o o • x) = B.push _ (E · o) δ l x := (B.push_left (old (oE o o).1) ..).trans (by simp only [mul, ite_true])
  have scale {x y : ℝ} (p : 0 ≤ y) (l : Fintype.card (Fin μ × Iic (0, C, L)) * x ≤ Fintype.card (Fin n) * y) : b * x ≤ (∑ q ≤ (I, C + 4, L + J), M.len q + η * m) * y := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul, card, Nat.cast_zero] at l
    grw [hi] at l; exact le_of_mul_le_mul_left (a := (μ : ℝ)) (by linarith) (by positivity)
  have com i {c} (l : Lies (M.T ∪ B.U)ᶜ c) (x) : (B.graded h).pr i * (c * x) = c * ((B.graded h).pr i * x) := ((B.lies_fn _).apart l disjoint_compl_right).commute.left_comm x
  refine ⟨Λ, fun b => (oΛ b).mono Set.sdiff_subset, fun i => ⨆ l, Z.map ((B.push _ (E · o) _ l).compLeft Bool),
    fun i => ⨆ l, (A ⊓ (left _ ((B.graded h).pr i)).range).map ((B.push _ (E · o) _ l).compLeft Bool), fun i l c => ?_, fun i l => ?_, fun a s ms l lJ c v k => ?_⟩
  · have one := B.le_dim_push mul o off (oE · o |>.2.1) (le l) (x := M.len ((0, C, L) + (i, 0, 0)) - θ * m) fun q k =>
      sub_le_iff_le_add.2 (thin.near (add_le_add k le_rfl) (le l) (by simpa using k.1)).2
    have two := le_of_mul_le_mul_left (c := 4 * ((I + 1) * (η * m))) ((scale (dim_nonneg ..) (dim_push_le mul o (B.push _ (E · o) (i, 0, 0)) (fix _) (W := ⊤) (W' := Z.map (.proj c))
      (by simp) (by rintro a b _ ⟨x, m, rfl⟩; exact ⟨_, kZ a b x m, rfl⟩))).trans (by grw [first c, size]; linarith)) (by positivity)
    have three := one.trans (dim_le_add _ (⨆ l, (Z.map (.proj c)).map (B.push _ (E · o) (i, 0, 0) l)) _)
    simp only [Submodule.map_top] at two
    rw [sup_bot_eq] at three
    rw [Submodule.map_iSup]
    refine le_trans (by linarith) (add_le_add (dim_mono (X := ⨆ l, (Z.map (.proj c)).map (B.push _ (E · o) (i, 0, 0) l)) (iSup_mono fun u => ?_) le_rfl) le_rfl)
    rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, m, rfl⟩, (B.push_op off (M.one_mem 0) (add_zero _) (le l) u).symm.trans (by rw [B.op_one, one_mul]; rfl)⟩
  · have one := scale (dim_nonneg ..) (dim_push_le mul o (fun l => (B.push _ (E · o) (i, 1, J) l).compLeft Bool) (fun l v => funext fun c => fix _ l (v c))
      (W := A ⊓ (left _ ((B.graded h).pr i)).range) (W' := ⊥)
      (by rintro a b _ ⟨m, v, rfl⟩; exact ⟨kA a b _ m, E a b • v, funext fun c => com i (old (oE a b).1) (v c)⟩) (by simp))
    have part : dim (A ⊓ (left _ ((B.graded h).pr i)).range) ⊥ ≤ ‖(B.graded h).pr i‖ + 3 * η := by
      have := (defect_mono (inf_le_left (b := (left _ ((B.graded h).pr i)).range))).trans last
      rw [defect_eq, sub_le_iff_le_add'] at this
      exact this.trans (add_le_add (le_trans (dim_mono (by rintro _ ⟨_, ⟨-, v, rfl⟩, rfl⟩; exact ⟨v true, rfl⟩) le_rfl) (dim_range _).le) le_rfl)
    simp only [Submodule.map_bot, iSup_bot] at one
    grw [part] at one
    have two := B.sum_len_mul_norm_pr_le h l (x := M.len ((0, C, L) + (i, 1, J)) + 2 * (θ * m)) fun q k => by
      have p : (i, C + 4, L + J) ≤ (I, C + 4, L + J) := ⟨l, le_rfl⟩
      linarith [(abs_le.1 (thin.abs_le (q := (i, q)) (r := (i, C + 4, L + J)) ⟨le_rfl, k⟩ p rfl)).2, (abs_le.1 (thin.abs_le (q := (0, C, L) + (i, 1, J)) (by simp) p (by simp))).1]
    have top := thin.size _ (le' l)
    have zero : 0 ≤ M.len ((0, C, L) + (i, 1, J)) := Mx.rk_nonneg _
    generalize M.len ((0, C, L) + (i, 1, J)) = x at two top zero ⊢
    have three : (1 + θ) * (x + 2 * (θ * m)) ≤ x + 5 * (η * m) := by nlinarith [mul_nonneg θ0 m0.le]
    have four : η * m * ‖(B.graded h).pr i‖ ≤ η * m * b := by gcongr; exact le_trans (by simpa using rank_mul_le_left (1 : K) _) b1
    grw [wide] at two
    have b0 := zero_lt_one.trans_le b1
    exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right size pos.le, mul_le_mul_of_nonneg_left three b0.le, mul_nonneg Im b0.le]) b0
  induction k using Submodule.iSup_induction' with
  | zero => simp [← Pi.zero_def]
  | add _ _ _ _ p q => simp only [Pi.add_apply, smul_add, mulVec_add]; exact add_mem p q
  | mem u _ k =>
    obtain ⟨x, k, rfl⟩ := k
    have w := (B.word h (sub ms) lJ).1
    have pr : (B.graded h).pr (tgt a) * (g a).op B = (g a).op B := B.ext fun q l m => by
      rw [mul_assoc]; refine (B.part_fn _ l m).trans ?_
      by_cases e : q.1 = tgt a
      exacts [by simp [e], by rw [(g a).part_other B e, smul_zero]]
    refine Submodule.mem_iSup_of_mem u ⟨_, ⟨mem a s ms l lJ c x k, fun b => Λ.Λ b ^ l * (B.op (0, 1, J) (s * S.ξ ^ l) * (ev c * ((g a).op B * x b))),
      funext fun d => ?_⟩, funext fun d => ?_⟩
    · change (B.graded h).pr _ * (_ * _) = _
      rw [com _ (old ((lying K _).pow_mem (oΛ d) l)), Commute.left_comm (a := (B.graded h).pr _) (B.commute_fn (Pi.single (tgt a) 1) w rfl), com _ (const c),
        ← mul_assoc _ _ (x d), pr]
    change B.push _ _ _ u (_ * _) = _
    rw [B.push_comm (old ((lying K _).pow_mem (oΛ d) l)) fun _ => ((oE ..).2.2 d).pow_right l, B.push_op (δ := (tgt a, 0, 0)) off w (by simp) (le' (l₂ a)),
      B.push_comm (const c) fun a => (((lies_ev c).mono Set.subset_union_right).apart (off a) disjoint_compl_right).commute.symm, (g a).push B (l₁ a) (l₂ a) off (by simp)]
    rfl

end FormsAsCovers.Summit.Products.Roofs
