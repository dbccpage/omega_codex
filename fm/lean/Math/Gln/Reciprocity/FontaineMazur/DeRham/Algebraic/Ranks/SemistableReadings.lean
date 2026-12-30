import Gln.Reciprocity.FontaineMazur.Traces.Subgroups

noncomputable section

open Function Finset Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Model
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.DeRham.Algebraic.Grading

variable {M : Model} {s : Finset ℕ} {B : ℝ} {a : ℕ → ℝ≥0} {Ω V W ι : Type} [Finite Ω] [Nonempty Ω]
  [AddCommGroup V] [Finite V] [AddCommGroup W] [Fintype ι] [DecidableEq ι]

theorem isBarycentre_whole (prime : ∀ p ∈ s, p.Prime) (pos : 0 < B) (a : ℕ → ℝ≥0) :
    M.IsBarycentre s B (fun p _ => a p • M.whole Ω) ((M.integral s fun p _ => a p).toNNReal • M.whole Ω) := by
  simpa using (M.isBarycentre_zero prime pos).coneAdd_smul (M.height_whole Ω) (M.height_neg _) (M.isOpposite _)
    (fun _ _ _ => M.splits _) fun p _ => a p

theorem norm_le_dist {z : ℕ → M.Point Ω} {u η η' : M.Point Ω} (h : M.IsBarycentre s B (fun p _ => a p • z p) η)
    (hz : ∀ p, M.HeightLE (z p) 0) (hu : M.HeightLE u 0) (h' : M.IsBarycentre s B (fun p _ => a p • (z p ∔ u)) η') :
    ‖η‖ ≤ dist η' ((M.integral s fun p _ => a p).toNNReal • u) := by
  have add := M.integral_mono (s := s) fun p _ v => M.le_pair_coneAdd v (B / p) (x := a p • z p) (u := a p • u)
    (by simpa using M.height_smul (hz p) (a p)) (by simpa using M.height_smul hu (a p)) η
  have test := h.le_inner h'
  have near := inner_sub_inner_le η η' ((M.integral s fun p _ => a p).toNNReal • u)
  rw [EuclideanCone.inner_smul_right, coe_toNNReal _ (M.integral_nonneg fun p _ _ => (a p).coe_nonneg)] at near
  simp only [Model.gain, integral_add, EuclideanCone.inner_smul_right, integral_mul_const, smul_coneAdd] at add test
  nlinarith [@dist_nonneg _ _ η' ((M.integral s fun p _ => a p).toNNReal • u)]

theorem norm_sq_le {A A' : AddSubgroup V} {C : ℕ → AddSubgroup V} (le : A' ≤ A) {J : ℕ → Prop} [DecidablePred J]
    (h : ∀ p, C p ⊓ A = if J p then A' else A) {η η' : M.Point V}
    (hη : M.IsBarycentre s B (fun p _ => a p • M.infoMod (C p)) η)
    (hη' : M.IsBarycentre s B (fun p _ => a p • M.infoMod (C p ⊔ A)) η') :
    ‖η‖ ^ 2 ≤ ‖η'‖ ^ 2 + (M.integral s fun p _ => if J p then a p else 0) ^ 2 * (logIndex A' - logIndex A) := by
  obtain ⟨D, indep, same⟩ := (isUniform_mk A').exists_complement (isUniform_mk A) (mk_factorsThrough le)
  obtain ⟨n, e, he, he'⟩ := indep.exists_equiv
  have top : M.infoMod A = M.relabel e (M.sum (M.sum (M.whole _) 0) 0) := by
    rw [← M.info_fst, ← M.info_comp_fst]
    exact (M.relabel_info_eq e fun x y => by rw [he, he, Subtype.val_inj]).symm
  have bottom : M.infoMod A' = M.relabel e (M.sum (M.sum (M.whole _) (M.whole _)) 0) := by
    rw [M.sum_whole]
    exact M.info_eq e fun x y => by simp only [same, he, he', Subtype.val_inj, Prod.ext_iff]
  have first p : ∃ b, M.infoMod (C p ⊔ A) = M.relabel e (M.sum (M.sum b 0) 0) := by
    obtain ⟨g, hg⟩ := exists_eq_comp (mk_factorsThrough (le_sup_right : A ≤ C p ⊔ A))
    refine ⟨M.info fun a => g a.1, ?_⟩
    rw [← M.info_comp_fst, ← M.info_comp_fst, Points.infoMod, hg]
    exact (M.relabel_info_eq e fun x y => by simp only [he]).symm
  choose b hb using first
  obtain ⟨ξ, hξ⟩ := M.exists_isBarycentre hη.prime hη.pos fun p _ => a p • b p
  obtain rfl := hη'.unique ((hξ.sum_zero.sum_zero.relabel e).congr fun p _ v => by
    simp [hb, ← Points.relabel_smul, Points.smul_sum])
  have key := norm_le_dist (u := M.infoMod A) hη (fun _ => M.height_info _) (M.height_info _)
    ((((hξ.coneAdd_smul (M.height_whole _) (M.height_neg _) (M.isOpposite _) (fun _ _ _ => M.splits _) fun p _ => a p).sum
      (isBarycentre_whole hη.prime hη.pos fun p => if J p then a p else 0)).sum_zero.relabel e).congr fun p _ v => by
      rw [(M.infoMod_coneAdd _ _).1, hb, h, coneAdd_comm (a p • b p)]
      split_ifs <;> simp [top, bottom, ← Points.relabel_coneAdd, Points.sum_coneAdd_sum, EuclideanCone.zero_smul,
        ← Points.relabel_smul, Points.smul_sum, smul_coneAdd])
  have nonneg : 0 ≤ M.integral s fun p v => if J p then a p else 0 := M.integral_nonneg fun _ _ _ => by positivity
  refine (pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) key 2).trans_eq ?_
  rw [← M.norm_infoMod_sq A, ← M.norm_infoMod_sq A', top, bottom]
  simp [← Points.relabel_smul, Points.smul_sum, Points.dist_sum_sq, dist_coneAdd_self,
    ← EuclideanCone.norm_def, EuclideanCone.norm_smul, Points.norm_sum_sq, mul_pow,
    apply_ite NNReal.toReal, nonneg]

section Flag

variable (E : V ≃+ (ι → W)) (l j : ℕ) (T : Finset ι)

def flag : AddSubgroup V :=
  ((AddSubgroup.pi T fun _ => (nsmulAddMonoidHom l).range).comap E.toAddMonoidHom).map (nsmulAddMonoidHom (l ^ j))

variable {E l j T}

theorem mem_flag {x : V} : x ∈ flag E l j T ↔ ∃ u, (∀ r ∈ T, ∃ w, l • w = E u r) ∧ l ^ j • u = x := .rfl

theorem flag_insert_le (r : ι) : flag E l j (insert r T) ≤ flag E l j T :=
  fun _ ⟨u, h, eq⟩ => ⟨u, fun i hi => h i (mem_insert_of_mem hi), eq⟩

theorem flag_univ : flag E l j univ = flag E l (j + 1) ∅ := by
  ext x; simp only [mem_flag, mem_univ, forall_const, pow_succ, mul_smul]
  refine ⟨fun ⟨u, h, eq⟩ => ?_, fun ⟨u, _, eq⟩ => ⟨l • u, fun r => ⟨E u r, by simp⟩, eq⟩⟩
  choose w hw using h
  exact ⟨E.symm w, by simp, by rwa [show l • E.symm w = u from E.injective (by ext; simp [hw])]⟩

theorem ker_sup_inf {e : V →+ W} {i r : ι} (onto : Surjective e) (near : ∀ x, ∃ w, e x = E x i + l • w) (out : r ∉ T) :
    (e.ker ⊔ flag E l j (insert r T)) ⊓ flag E l j T = if i = r then flag E l j (insert r T) else flag E l j T := by
  have ne : ∀ t ∈ T, t ≠ r := fun t ht eq => out (eq ▸ ht)
  split_ifs with eq
  · subst eq
    rw [sup_comm, sup_inf_assoc_of_le _ (flag_insert_le _)]
    refine sup_of_le_left fun x ⟨zero, hx⟩ => ?_
    obtain ⟨u, hu, rfl⟩ := mem_flag.1 hx
    obtain ⟨w, hw⟩ := near u
    refine mem_flag.2 ⟨u - E.symm (Pi.single i (e u)), (forall_mem_insert ..).2 ⟨⟨-w, by simp [hw]⟩,
      fun t ht => by simpa [ne t ht] using hu t ht⟩, ?_⟩
    rw [smul_sub, ← map_nsmul, ← Pi.single_nsmul, ← map_nsmul, show e _ = 0 from zero]; simp
  refine inf_of_le_right fun x hx => ?_
  obtain ⟨u, hu, rfl⟩ := mem_flag.1 hx
  obtain ⟨w, hw⟩ := near (E.symm (Pi.single r (E u r)))
  obtain ⟨y, rfl⟩ := onto w
  refine AddSubgroup.mem_sup.2 ⟨l ^ j • (E.symm (Pi.single r (E u r)) - l • y), by simp [hw, eq], _,
    mem_flag.2 ⟨u - E.symm (Pi.single r (E u r)) + l • y, (forall_mem_insert ..).2 ⟨⟨E y r, by simp⟩, fun t ht => ?_⟩, rfl⟩,
    by rw [← smul_add]; congr 1; abel⟩
  obtain ⟨w, hw⟩ := hu t ht
  exact ⟨w + E y t, by simp [hw, ne t ht]⟩

end Flag

theorem isBarycentre_info (E : V ≃+ (ι → W)) {l k : ℕ} (kills : ∀ x : V, l ^ k • x = 0) {e : ℕ → V →+ W} {i : ℕ → ι}
    (onto : ∀ p, Surjective (e p)) (near : ∀ p x, ∃ w, e p x = E x (i p) + l • w) {c : ℝ≥0}
    (even : ∀ r, (M.integral s fun p _ => if i p = r then a p else 0) = c) (prime : ∀ p ∈ s, p.Prime) (pos : 0 < B) :
    M.IsBarycentre s B (fun p _ => a p • M.info (e p)) (c • M.whole V) := by
  choose η hη using fun A : AddSubgroup V => M.exists_isBarycentre prime pos fun p _ => a p • M.infoMod ((e p).ker ⊔ A)
  let N A := ‖η A‖ ^ 2 - c ^ 2 * logIndex A
  have step j T : N (flag E l j T) ≤ N (flag E l j ∅) := by
    induction T using Finset.induction with
    | empty => rfl
    | insert r T out ih =>
      have := norm_sq_le (flag_insert_le r) (fun p => ker_sup_inf (j := j) (onto p) (near p) out) (hη _)
        ((hη (flag E l j T)).congr fun p _ _ => by rw [sup_assoc, sup_of_le_right (flag_insert_le r)])
      rw [even] at this
      dsimp only [N] at ih ⊢; linarith
  have all j : N (flag E l j ∅) ≤ 0 := by
    induction j with
    | succ j ih => rw [← flag_univ]; exact (step ..).trans ih
    | zero =>
      have zero : M.infoMod (⊤ : AddSubgroup V) = 0 := M.info_of_forall_eq fun _ _ => QuotientAddGroup.eq.2 trivial
      have := (hη ⊤).unique ((M.isBarycentre_zero prime pos).congr (by simp [zero]))
      rw [show flag E l 0 ∅ = ⊤ by ext; simp [mem_flag]]
      simp [N, this, logIndex]
  have short := all k
  rw [show flag E l k ∅ = ⊥ by ext; simp [mem_flag, kills, eq_comm]] at short
  have h := (hη ⊥).congr (z' := fun p _ => a p • M.info (e p)) fun p _ _ => by
    rw [sup_bot_eq]
    exact congrArg _ (M.info_congr fun x y => by simp [QuotientAddGroup.eq_iff_sub_mem, sub_eq_zero])
  have total := M.integral_sum s univ fun r p _ => if i p = r then a p else 0
  simp only [sum_ite_eq, mem_univ, if_true, even, sum_const, card_univ, nsmul_eq_mul] at total
  have mass := h.mass_eq
  simp only [Points.mass_smul, M.mass_info (isUniform_addMonoidHom _), logRange_of_surjective (onto _),
    integral_mul_const, total] at mass
  have card : log (Nat.card V) = Fintype.card ι * log (Nat.card W) := by simp [Nat.card_congr E.toEquiv, Nat.card_fun]
  simp only [N, logIndex, AddSubgroup.index_bot, card] at short
  suffices dist (η ⊥) (c • M.whole V) ^ 2 ≤ 0 from dist_eq_zero.1 (by simpa using this) ▸ h
  rw [dist_sq_eq, EuclideanCone.norm_smul, mul_pow, M.norm_whole_sq, EuclideanCone.inner_smul_right, M.inner_whole, mass, card]
  linarith

def equalWeight (s : Finset ℕ) (p : ℕ) : ℝ≥0 := ⟨p / (log p * #s), by positivity⟩

theorem integral_equalWeight (prime : ∀ p ∈ s, p.Prime) (f : ∀ p, M.Place p → ℝ) :
    (M.integral s fun p v => equalWeight s p * f p v) = 𝔼 p ∈ s, 𝔼 v, f p v := by
  rw [expect_eq_sum_div_card, sum_div]
  refine sum_congr rfl fun p hp => ?_
  have := (prime p hp).log_pos
  have := (prime p hp).pos
  rw [← mul_expect]
  change _ * (p / (log p * #s) * _) = _
  field_simp

theorem exists_pair_le {θ c : ℝ} (hθ : 0 < θ) (ne : s.Nonempty) {z : ℕ → M.Point Ω} {η Z : M.Point Ω}
    (h : M.IsBarycentre s (θ * #s / 2) (fun p _ => equalWeight s p • z p) η) (height : M.HeightLE Z c) :
    ∃ p ∈ s, 𝔼 v : M.Place p, (M.atDepth v 1).pair (z p) Z ≤ ⟪Z, η⟫ + c / (θ * #s / 2) + θ * ‖z p‖ ^ 2 / 2 := by
  have test := h.gain_le height
  simp only [Model.gain, M.pair_smul] at test
  rw [integral_equalWeight h.prime] at test
  obtain ⟨p, hp, le⟩ := exists_le_of_expect_le ne test
  have := (h.prime p hp).log_pos
  have := (h.prime p hp).pos
  have := ne.card_pos
  rw [show (equalWeight s p : ℝ) * (θ * #s / 2 / p) = θ / (2 * log p) by change p / (log p * #s) * _ = _; field_simp] at le
  have two := log_le_log two_pos (y := p) (mod_cast (h.prime p hp).two_le)
  refine ⟨p, hp, (expect_le_expect fun v _ => M.swap v hθ (δ' := θ / (2 * log p)) (by positivity)
    (by rw [mul_one]; exact div_le_self hθ.le (by linarith [log_two_gt_d9])) _ _).trans ?_⟩
  rw [expect_add_distrib, Fintype.expect_const]
  linarith

end FontaineMazurTheory.DeRham.Algebraic.Grading
