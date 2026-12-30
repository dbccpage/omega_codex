import Gln.GaussianModel.AllRanks.Variety.NarrowDenominators
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Ambient.Subquotients

noncomputable section
namespace FormsAsCovers.Summit.Free
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule MulOpposite Finset
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal

variable {C R M N ι κ : Type} [OpField C] [OpField R] [Consts C R] [AddCommGroup M] [Module Cᵐᵒᵖ M] [AddCommGroup N] [Module Cᵐᵒᵖ N] {ε : ℝ≥0∞}

theorem exists_into {α : Type} [MulAction 𝔖 α] {x : α} {A T : Set Site} (c : A.Countable) (l : Lies T x) (J : Site ↪ Site) :
    ∃ g : 𝔖, (∀ s ∈ A, g s = s) ∧ Lies (A ∩ T ∪ Set.range J) (g • x) := by
  obtain ⟨S, sub, k, l⟩ := l.exists_countable
  obtain ⟨g, f, m⟩ := Rate.exists_into J c k
  refine ⟨g, f, (l.image g).mono (Set.image_subset_iff.2 fun s i => ?_)⟩
  by_cases a : s ∈ A
  exacts [.inl ((f s a).symm ▸ ⟨a, sub i⟩), .inr (m ⟨s, ⟨i, a⟩, rfl⟩).1]

variable [Algebra ℚ C]

theorem exists_pencil (fin : Rk (⊤ : Submodule Cᵐᵒᵖ M) ⊥ ≠ ∞) (f g : M →ₗ[Cᵐᵒᵖ] N) (p : ε ≠ 0) :
    ∃ n : ℕ, Rk (n • f + g).ker ⊥ ≤ Rk (f.ker ⊓ f.range.comap g) ⊥ + ε := by
  by_contra! h
  let S (k : ℕ) := (range k).sup fun n => (n • f + g).ker
  have step (k : ℕ) : Rk ((k • f + g).ker ⊓ S k) ⊥ ≤ Rk (f.ker ⊓ f.range.comap g) ⊥ := by
    have a : S k ≤ f.range.comap g := Finset.sup_le fun n _ v m => ⟨-(n • v), by simpa [neg_eq_iff_add_eq_zero] using m⟩
    have b : (S k).map f ≤ (S k).map (k • f + g) := map_le_iff_le_comap.2 <| Finset.sup_le fun n l v m => by
      have u : IsUnit ((k : Cᵐᵒᵖ) - n) := by simpa using (IsUnit.mk0 ((k : ℚ) - n) (sub_ne_zero.2 (mod_cast (mem_range.1 l).ne'))).map (algebraMap ℚ Cᵐᵒᵖ)
      refine (smul_mem_iff' _ u.unit).1 ⟨v, Finset.le_sup (f := fun n : ℕ => (n • f + g).ker) l m, ?_⟩
      have : g v = -(n • f v) := eq_neg_of_add_eq_zero_right m
      simp [Units.smul_def, sub_smul, Nat.cast_smul_eq_nsmul, this, ← sub_eq_add_neg]
    refine le_trans ?_ (Rk.mono_left (inf_le_inf_left f.ker a))
    rw [inf_comm, inf_comm f.ker]
    refine ENNReal.le_of_add_le_add_left (a := Rk ((S k).map f) ⊥) (ne_top_of_le_ne_top fin ((Rk.map_bot ..).trans_le (Rk.mono le_top bot_le))) ?_
    rw [Rk.map_add_ker, ← Rk.map_add_ker (k • f + g) (S k)]; gcongr
  have grow (k : ℕ) : k * ε ≤ Rk (S k) ⊥ := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ENNReal.le_of_add_le_add_right (a := Rk ((k • f + g).ker ⊓ S k) ⊥) (ne_top_of_le_ne_top fin (Rk.mono_left le_top)) ?_
      rw [show S (k + 1) = (k • f + g).ker ⊔ S k by simp [S, range_add_one], Rk.sup_add_inf bot_le]
      grw [step, ← ih, ← h k]; apply le_of_eq; push_cast; ring
  obtain ⟨k, l⟩ := ENNReal.exists_nat_mul_gt p fin
  exact l.not_ge ((grow k).trans (Rk.mono_left le_top))

theorem exists_greatest {G : Type} [AddCommMonoid G] (fin : Rk (⊤ : Submodule Cᵐᵒᵖ M) ⊥ ≠ ∞) (f : G →+ M →ₗ[Cᵐᵒᵖ] N) (p : ε ≠ 0) :
    ∃ a, ∀ b, Rk ((f a).ker.map (f b)) (f a).range ≤ ε := by
  have top (X : Submodule Cᵐᵒᵖ M) : Rk X ⊥ ≠ ∞ := ne_top_of_le_ne_top fin (Rk.mono_left le_top)
  have half := (ENNReal.half_pos p).ne'
  obtain ⟨a, l⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right (a := ⨅ a, Rk (f a).ker ⊥) (ne_top_of_le_ne_top (top _) (iInf_le _ 0)) half)
  refine ⟨a, fun b => ?_⟩
  obtain ⟨n, k⟩ := exists_pencil fin (f a) (f b) half
  refine ENNReal.le_of_add_le_add_right (top ((f a).ker ⊓ (f a).range.comap (f b))) ?_
  grw [Rk.map_add_comap (f b) bot_le, l, iInf_le _ (n • a + b), map_add, map_nsmul, k, add_assoc, ENNReal.add_halves, add_comm]

variable [Fintype ι] [Fintype κ]

omit [Algebra ℚ C] in
@[simps] def comb (w : ι → N) : (ι → C) →ₗ[Cᵐᵒᵖ] N where
  toFun x := ∑ a, op (x a) • w a
  map_add' := by simp [add_smul, sum_add_distrib]
  map_smul' := by simp [smul_sum, mul_smul]

omit [Algebra ℚ C] in
theorem range_comb (w : ι → N) : (comb (C := C) w).range = span Cᵐᵒᵖ (.range w) := by
  ext; rw [mem_span_range_iff_exists_fun]; exact ⟨fun ⟨x, e⟩ => ⟨_, e⟩, fun ⟨x, e⟩ => ⟨(x · |>.unop), e⟩⟩

variable [Serves C R]

omit [Algebra ℚ C] in
theorem exists_large (s : ι → R) (Z : Submodule Cᵐᵒᵖ (ι → C)) {r Λ : ℝ} (p : 0 < Λ) (l : Rk ⊤ Z < .ofReal (Λ * r)) :
    ∃ x ∈ Z, excess C Λ (.range s) ∅ ≤ r + ‖comb s x‖ := by
  obtain ⟨_, le, ⟨t, rfl⟩, near⟩ := Rk.exists_fg_near (X := Z) (Y := ⊥) (Rk.ne_top _ _) (tsub_pos_of_lt l).ne'
  obtain ⟨z, m, dvd⟩ := exists_sample C (t.finite_toSet.image (comb s))
  rw [span_image] at m
  obtain ⟨x, m, rfl⟩ := m
  refine ⟨x, le m, excess_le (pos_of_mul_pos_right (ENNReal.ofReal_pos.1 l.pos) p.le).le ?_⟩
  rw [sup_bot_eq] at near
  grw [← range_comb, Rk.range_left, Rk.triangle _ Z, ← add_tsub_cancel_of_le l.le, ← near]
  gcongr _ + Rk _ ?_
  exact span_le.2 fun v m => mem_sup_right (dvd _ ⟨v, m, rfl⟩)

omit [Algebra ℚ C] in
theorem Rk_copy_le {m : Type} (g : 𝔖) (S : Set (m → C)) : Rk (span Cᵐᵒᵖ ((g • ·) '' S)) ⊥ ≤ Rk (span Cᵐᵒᵖ S) ⊥ :=
  Rk_image_le (MulSemiringAction.toRingHom 𝔖 C g) (DistribSMul.toAddMonoidHom (m → C) g) (fun _ _ => funext fun _ => smul_mul' ..) S (by simp)

theorem exists_kernel (w : ι → κ → N) {n : ℕ} (z : 0 < n) (p : ε ≠ 0) {V : Submodule Cᵐᵒᵖ N} (mem : ∀ a j, w a j ∈ V) (S : Subring C) (o : ∀ c, od c ∈ S) :
    ∃ (y : κ → S) (Z : Submodule Cᵐᵒᵖ (ι → C)), Rk ⊤ Z ≤ n * Rk V ⊥ ∧ ∀ θ ∈ S, Rk (⨆ j, Z.map (comb (op θ • w · j)))
      (span Cᵐᵒᵖ (.range fun a => comb (w a) fun j => y j * od (corner C n))) ≤ ε := by
  classical
  let f : (κ → S) →+ (ι → C) →ₗ[Cᵐᵒᵖ] N := .mk' (fun y => comb fun a => comb (w a) fun j => y j * od (corner C n)) fun _ _ =>
    LinearMap.ext fun _ => by simp only [comb_apply, LinearMap.add_apply, Pi.add_apply, Subring.coe_add, add_mul, op_add, add_smul, sum_add_distrib, smul_add]
  obtain ⟨δ, q, small⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := Fintype.card κ * n) (by finiteness) p
  obtain ⟨y, h⟩ := exists_greatest (Rk.ne_top _ _) f (ε := δ) (mod_cast q.ne')
  obtain ⟨a, b, one⟩ := exists_compression (x := corner C n) (n := n) (by simp [corner_spec.2, z.ne'])
  let L (k) := DistribSMul.toLinearMap Cᵐᵒᵖ (ι → C) (od (b k))
  refine ⟨y, ⨅ k, (f y ∘ₗ L k).ker, (Rk.iInf_le_sum ..).trans ((sum_le_card_nsmul _ _ (Rk V ⊥) fun k _ => ?_).trans (by simp)), fun θ m => ?_⟩
  · rw [← Rk.map_bot]
    exact Rk.mono_left (map_le_iff_le_comap.2 fun _ _ => V.sum_mem fun _ _ => V.smul_mem _ (V.sum_mem fun _ _ => V.smul_mem _ (mem ..)))
  refine (Rk.iSup_le_sum ..).trans ((sum_le_card_nsmul _ _ (∑ _ : Fin n, (δ : ℝ≥0∞)) fun j _ => ?_).trans (small.le.trans_eq' (by simp; ring)))
  let t (k) : κ → S := Pi.single j ⟨θ * od (a k), mul_mem m (o _)⟩
  rw [← range_comb]
  refine le_trans (Rk.mono_left ?_) ((Rk.iSup_le_sum ..).trans (sum_le_sum fun k _ => h (t k)))
  rintro _ ⟨x, m, rfl⟩
  have e (k) : f (t k) (L k x) = ∑ i, op (θ * od (a k * corner C n * b k) * x i) • w i j := sum_congr rfl fun i _ => by
    simp +contextual [t, L, Fintype.sum_eq_single j, mul_smul]
  refine Set.mem_of_eq_of_mem ?_ (Submodule.sum_mem_iSup fun k => mem_map_of_mem (r := L k x) (by exact (mem_iInf _).1 m k))
  simp only [e]
  rw [sum_comm]
  simp only [← sum_smul, ← op_sum, ← sum_mul, ← mul_sum, ← map_sum, one, map_one, mul_one]
  simp [mul_smul]

theorem exists_generator {m : Type} [Fintype m] (s : ι → R) (w : ι → κ → m → C) {n : ℕ} (z : 0 < n) {r Λ : ℝ} (pos : 0 < Λ) (p : ε ≠ 0)
    {V : Submodule Cᵐᵒᵖ (m → C)} (mem : ∀ a j, w a j ∈ V) (l : n * Rk V ⊥ < .ofReal (Λ * r)) :
    ∃ (y : κ → C) (c : ι → C), excess C Λ (.range s) ∅ ≤ r + ‖comb s c‖ ∧ Rk (span Cᵐᵒᵖ (.range fun j => comb (w · j) (ev <| c ·))) ⊥ ≤
      Rk (span Cᵐᵒᵖ (.range fun a => comb (w a) fun j => od (y j * corner C n))) ⊥ + ε := by
  obtain ⟨T, cT, lies⟩ := exists_lies (w, (ev <| s ·), od (corner C n))
  simp only [lies_prod] at lies
  have cA : (T ∩ .range even).Countable := cT.mono Set.inter_subset_left
  obtain ⟨y, Z, co, h⟩ := exists_kernel w z p mem (lying C (T ∩ .range even)ᶜ) fun c => (lies_range_odd_oddEmbedding c).mono fun _ o e => disjoint_halves.notMem_of_mem_left e.2 o
  obtain ⟨x, mx, big⟩ := exists_large (ev <| s ·) Z pos (co.trans_lt l)
  obtain ⟨g, fg, ev'⟩ := exists_into cA (Nominal.lies x) even
  choose c e using fun a => Rate.exists_ev ((ev'.mono (Set.union_subset (fun _ m => m.1.2) le_rfl)).apply a)
  obtain ⟨u, onto⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range x)
  obtain ⟨_, ⟨θ, rfl⟩, off, swap⟩ := OpField.swaps g _ u cA fg
  replace e (a) : ev (c a) = θ * x a * ↑θ⁻¹ := by obtain ⟨k, q⟩ := onto ⟨a, rfl⟩; rw [← q, swap, θ.mul_inv_cancel_right, q, e]; rfl
  obtain ⟨γ, fγ, od'⟩ := exists_into (x := fun j => (y j).1) cT (lies_pi.2 fun j => (y j).2) odd
  choose v k using fun j => exists_oddEmbedding_eq ((od'.mono (Set.union_subset (fun t m => (TestsBoundedBy.even_or_odd t).resolve_left (m.2 ⟨m.1, ·⟩)) le_rfl)).apply j)
  refine ⟨v, c, ?_, ?_⟩
  · have : ev (comb s c) = emb C R θ * comb (ev <| s ·) x * emb C R ↑θ⁻¹ := by
      simp only [comb_apply, map_sum, mul_sum, sum_mul, smul_eq, unop_op, map_mul, ← map_ev, e, ← mul_assoc,
        (commute_off off ((lies.2.1.apply _).inter (lies_ev _))).eq]
    rw [← norm_hom ev, this, rank_mul_unit ((Units.isUnit _).map _), rank_unit_mul (θ.isUnit.map _), ← excess_ev (Set.finite_range s) Set.finite_empty]
    rwa [Set.image_empty, ← Set.range_comp]
  refine (Rk.triangle ..).trans ((add_le_add (le_trans (Rk.mono_left ?_) (h θ off)) (le_trans (le_of_eq ?_) (Rk_copy_le γ⁻¹ _))).trans_eq (add_comm ..))
  · exact span_le.2 (Set.range_subset_iff.2 fun j => mem_iSup_of_mem j ⟨op (↑θ⁻¹ : C) • x, Z.smul_mem _ mx, by simp [e, mul_smul, smul_sum]⟩)
  rw [← Set.range_comp]
  refine congrArg (fun f => Rk (span Cᵐᵒᵖ (.range f)) ⊥) (funext fun a => eq_inv_smul_iff.2 (funext fun i => ?_))
  have this (j) : γ • w a j i = w a j i := congr($(lies.1.fixed fγ) a j i)
  simp [smul_sum, k, this, lies.2.2.fixed fγ]

end FormsAsCovers.Summit.Free
