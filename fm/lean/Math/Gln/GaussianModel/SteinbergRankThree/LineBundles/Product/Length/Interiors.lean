import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.RelativeLength

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms ValuedField Lam MulOpposite Filter Topology
open scoped ENNReal

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {M M' : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [AddCommGroup M'] [Module (Bop K)ᵐᵒᵖ M']
  {ι : Type} {J : Sort*} {A B C : Submodule (UnitBallSubring₆ K) M} {x : M} {s t : ℝ}

theorem mulPower_apply (t : ℝ) (x : M) : mulPower K M t x = op (Bop.power K t).1 • x := rfl

theorem mulPower_injective (t : ℝ) : Function.Injective (mulPower K M t) := fun _ _ => (Bop.power K t).isUnit.op.smul_left_cancel.1

theorem tendsto_norm_power : Tendsto (fun t => ‖(Bop.power K t).1‖) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (tendsto_rpow_atBot_of_base_gt_one _ Bop.one_lt).comp tendsto_neg_atTop_atBot

theorem integral_linear_map_smul_operator (f : M →ₗ[UnitBallSubring₆ K] M') (c : (Bop K)ᵐᵒᵖ) (x : M) : f (c • x) = c • f x := by
  obtain ⟨t, a, b⟩ := (((tendsto_norm_power (K := K)).eventually_le_const one_pos).and
    (((tendsto_norm_power (K := K)).const_mul ‖c.unop‖).eventually_le_const (u := 1) (by simp))).exists
  have h (d : (Bop K)ᵐᵒᵖ) (l : ‖d.unop‖ ≤ 1) (y : M) : f (d • y) = d • f y := f.map_smul ⟨d, l⟩ y
  apply mulPower_injective (K := K) t
  rw [mulPower_apply, mulPower_apply, ← h (op (Bop.power K t).1) (by rwa [unop_op]), ← mul_smul, ← mul_smul, h]
  rw [unop_mul, unop_op]; exact (norm_mul_le ..).trans b

@[simps] def toBoundedOperatorLinear (f : M →ₗ[UnitBallSubring₆ K] M') : M →ₗ[(Bop K)ᵐᵒᵖ] M' := ⟨⟨f, f.map_add⟩, integral_linear_map_smul_operator f⟩

theorem apply_comb [Fintype ι] (f : M →ₗ[UnitBallSubring₆ K] M') (v : ι → M) (c) : f (comb K v c) = comb K (fun i => f (v i)) c := by
  rw [comb_apply, comb_apply, map_sum]; simp only [integral_linear_map_smul_operator]

private theorem exists_smul {a : Bop K} (o : a.On ∅) (e : a.lattice = ball t) :
    (∃ y ∈ A, op a • y = x) ↔ ∃ c : Bop K, ‖c‖ ≤ (ℓ : ℝ) ^ (-t) ∧ ∃ y ∈ A, op c • y = x := by
  refine ⟨fun h => ⟨a, Bop.norm_le_iff.2 e.le, h⟩, fun ⟨c, l, y, m, k⟩ => ?_⟩
  obtain ⟨d, i, rfl⟩ := Bop.lattice_le_iff.1 (le_trans (Bop.norm_le_iff.1 l) e.ge)
  exact ⟨op d • y, A.smul_mem ⟨op d, i⟩ m, by rwa [← mul_smul, ← op_mul, ← (o.central d).eq]⟩

theorem mem_deep : x ∈ deep t A ↔ ∃ c : Bop K, ‖c‖ ≤ (ℓ : ℝ) ^ (-t) ∧ ∃ y ∈ A, op c • y = x := exists_smul (Bop.on_power ∅ t) (by simp [Bop.lattice])

@[simp] theorem deep_zero (A : Submodule (UnitBallSubring₆ K) M) : deep 0 A = A := by ext; rw [mem_deep, ← exists_smul .one Bop.lattice_one]; simp

@[simp] theorem deep_deep (s t) (A : Submodule (UnitBallSubring₆ K) M) : deep s (deep t A) = deep (s + t) A := by
  ext; rw [mem_deep (t := s + t), ← exists_smul ((Bop.on_power (K := K) ∅ t).mul (Bop.on_power ∅ s)) (by simp [Bop.lattice, add_comm])]
  simp [deep, mulPower_apply, mul_smul]

@[gcongr] theorem deep_mono (l : t ≤ s) (h : A ≤ B) : deep s A ≤ deep t B := fun _ m =>
  let ⟨c, k, y, m, e⟩ := mem_deep.1 m
  mem_deep.2 ⟨c, k.trans (Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le (neg_le_neg l)), y, h m, e⟩

theorem deep_le (p : 0 ≤ t) : deep t A ≤ A := (deep_mono p le_rfl).trans (deep_zero A).le

theorem deep_le_iff : deep t A ≤ B ↔ A ≤ deep (-t) B :=
  ⟨fun h => by simpa using deep_mono (le_refl (-t)) h, fun h => by simpa using deep_mono (le_refl t) h⟩

theorem le_deep_iff : A ≤ deep t B ↔ deep (-t) A ≤ B := by rw [deep_le_iff, neg_neg]

@[simp] theorem deep_bot (t) : deep t (⊥ : Submodule (UnitBallSubring₆ K) M) = ⊥ := Submodule.map_bot _

theorem deep_sup (t) (A B : Submodule (UnitBallSubring₆ K) M) : deep t (A ⊔ B) = deep t A ⊔ deep t B := Submodule.map_sup ..

theorem deep_iSup (t) (A : J → Submodule (UnitBallSubring₆ K) M) : deep t (⨆ a, A a) = ⨆ a, deep t (A a) := Submodule.map_iSup ..

theorem deep_inf (t) (A B : Submodule (UnitBallSubring₆ K) M) : deep t (A ⊓ B) = deep t A ⊓ deep t B := Submodule.map_inf _ (mulPower_injective t)

theorem map_deep (f : M →ₗ[UnitBallSubring₆ K] M') (t A) : (deep t A).map f = deep t (A.map f) := by
  simp only [deep, ← Submodule.map_comp]; exact congrArg (A.map ·) (LinearMap.ext (integral_linear_map_smul_operator f _))

theorem comap_deep (f : M →ₗ[UnitBallSubring₆ K] M') (t A) : (deep t A).comap f = deep t (A.comap f) := eq_of_forall_le_iff fun B => by
  simp only [← Submodule.map_le_iff_le_comap, le_deep_iff, map_deep]

@[simp] theorem deep_restrict (t) (F : Submodule (Bop K)ᵐᵒᵖ M) : deep t (F.restrictScalars (UnitBallSubring₆ K)) = F.restrictScalars _ := by
  have h t : deep t (F.restrictScalars (UnitBallSubring₆ K)) ≤ F.restrictScalars _ := Submodule.map_le_iff_le_comap.2 fun _ => F.smul_mem _
  exact (h t).antisymm (le_deep_iff.2 (h _))

theorem deep_cols [Fintype ι] (t) (Y : K.Mod ι) : deep t (cols Y) = cols (twist t Y) := by
  have h t (Y : K.Mod ι) : deep t (cols Y) ≤ cols (twist t Y) := Submodule.map_le_iff_le_comap.2 fun v m => by
    rwa [Submodule.mem_comap, mem_cols, mulPower_apply, column_smul, act_comp, unop_op, Bop.val_power, act_scalarMap, act_twist, twist_le_twist_iff]
  exact (h ..).antisymm (le_deep_iff.2 (by simpa using h (-t) (twist t Y)))

@[simp] theorem relLength_deep (t) (A B : Submodule (UnitBallSubring₆ K) M) : relLength (deep t A) (deep t B) = relLength A B := relLength_map_eq (mulPower_injective t) ..

@[simp] theorem rlen_deep_deep (t) (A B : Submodule (UnitBallSubring₆ K) M) : rlen (deep t A) (deep t B) = rlen A B := by simp [rlen]

theorem mem_span_iff_deep : x ∈ Submodule.span (Bop K)ᵐᵒᵖ (A : Set M) ↔ ∃ t, x ∈ deep t A := by
  refine ⟨fun h => ?_, fun ⟨t, y, m, e⟩ => e ▸ Submodule.smul_mem _ _ (Submodule.subset_span m)⟩
  induction h using Submodule.span_induction with
  | mem x m => exact ⟨0, by simpa⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add x y _ _ a b =>
    obtain ⟨⟨s, a⟩, t, b⟩ := And.intro a b
    exact ⟨min s t, add_mem (deep_mono inf_le_left le_rfl a) (deep_mono inf_le_right le_rfl b)⟩
  | smul c x _ a =>
    obtain ⟨⟨s, l⟩, t, a⟩ := And.intro c.unop.exists_divisible a
    exact ⟨s + t, deep_deep s t A ▸ mem_deep.2 ⟨_, Bop.norm_le_iff.2 l, x, a, rfl⟩⟩

theorem deep_le_latticeInterior (p : 0 < t) : deep t A ≤ opn A := le_iSup (fun t : {t : ℝ // 0 < t} => deep t A) ⟨t, p⟩

theorem submoduleInterior_le (A : Submodule (UnitBallSubring₆ K) M) : opn A ≤ A := iSup_le fun t => deep_le t.2.le

@[gcongr] theorem openPart_mono (h : A ≤ B) : opn A ≤ opn B := iSup_mono fun _ => deep_mono le_rfl h

theorem mem_submoduleInterior : x ∈ opn A ↔ ∃ t > 0, x ∈ deep t A := by
  have : Nonempty {t : ℝ // 0 < t} := ⟨1, one_pos⟩
  rw [opn, Submodule.mem_iSup_of_directed _ (Antitone.directed_le (f := fun t : {t : ℝ // 0 < t} => deep t A) fun _ _ l => deep_mono l le_rfl)]; simp

theorem map_latticeInterior (f : M →ₗ[UnitBallSubring₆ K] M') (A) : (opn A).map f = opn (A.map f) := by simp only [opn, Submodule.map_iSup, map_deep]

theorem comap_latticeInterior (f : M →ₗ[UnitBallSubring₆ K] M') (A) : (opn A).comap f = opn (A.comap f) := by ext; simp only [Submodule.mem_comap, mem_submoduleInterior, ← comap_deep]

theorem deep_latticeInterior (t) (A : Submodule (UnitBallSubring₆ K) M) : deep t (opn A) = opn (deep t A) := map_latticeInterior ..

@[simp] theorem latticeInterior_idem (A : Submodule (UnitBallSubring₆ K) M) : opn (opn A) = opn A := (submoduleInterior_le _).antisymm <| iSup_le fun t => by
  simpa using (deep_mono le_rfl (deep_le_latticeInterior (A := A) (half_pos t.2))).trans (deep_le_latticeInterior (half_pos t.2))

@[simp] theorem latticeInterior_bot : opn (⊥ : Submodule (UnitBallSubring₆ K) M) = ⊥ := bot_unique (submoduleInterior_le _)

@[simp] theorem latticeInterior_restrictScalars (F : Submodule (Bop K)ᵐᵒᵖ M) : opn (F.restrictScalars (UnitBallSubring₆ K)) = F.restrictScalars _ :=
  (submoduleInterior_le _).antisymm ((deep_restrict 1 F).ge.trans (deep_le_latticeInterior one_pos))

theorem latticeInterior_sup (A B : Submodule (UnitBallSubring₆ K) M) : opn (A ⊔ B) = opn A ⊔ opn B := by simp only [opn, deep_sup, iSup_sup_eq]

theorem latticeInterior_iSup (A : J → Submodule (UnitBallSubring₆ K) M) : opn (⨆ a, A a) = ⨆ a, opn (A a) := by simp only [opn, deep_iSup]; exact iSup_comm

theorem submoduleInterior_inf (A B : Submodule (UnitBallSubring₆ K) M) : opn (A ⊓ B) = opn A ⊓ opn B := (le_inf (openPart_mono inf_le_left) (openPart_mono inf_le_right)).antisymm fun x m => by
  obtain ⟨⟨s, p, a⟩, t, q, b⟩ := And.intro (mem_submoduleInterior.1 m.1) (mem_submoduleInterior.1 m.2)
  exact deep_le_latticeInterior (lt_min p q) ((deep_inf ..).ge ⟨deep_mono inf_le_left le_rfl a, deep_mono inf_le_right le_rfl b⟩)

theorem eventually_le_rpow {r : ℝ} (l : r < 1) : ∀ᶠ t in 𝓝[>] (0 : ℝ), r ≤ (ℓ : ℝ) ^ (-t) :=
  nhdsWithin_le_nhds ((((Real.continuous_const_rpow (one_pos.trans Bop.one_lt).ne').comp continuous_neg).tendsto' 0 1 (by simp)).eventually_const_le l)

theorem mem_latticeInterior_iff_smul : x ∈ opn A ↔ ∃ c : Bop K, ‖c‖ < 1 ∧ ∃ y ∈ A, op c • y = x := by
  simp only [mem_submoduleInterior, mem_deep]
  exact ⟨fun ⟨t, p, c, l, h⟩ => ⟨c, l.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg Bop.one_lt (neg_neg_of_pos p)), h⟩,
    fun ⟨c, l, h⟩ => ((eventually_le_rpow l).and self_mem_nhdsWithin).exists.imp fun t k => ⟨k.2, c, k.1, h⟩⟩

theorem mem_latticeInterior_cols_ball [Fintype ι] {v : ι → Bop K} : v ∈ opn (cols (ball 0)) ↔ ∀ i, ‖v i‖ < 1 := by
  simp only [mem_submoduleInterior, deep_cols, twist_ball, add_zero, mem_cols_ball]
  exact ⟨fun ⟨t, p, l⟩ i => (l i).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg Bop.one_lt (neg_neg_of_pos p)),
    fun h => (eventually_mem_nhdsWithin.and (eventually_all.2 fun i => eventually_le_rpow (h i))).exists⟩

theorem mem_openLat [Fintype ι] {v : ι → M} : x ∈ openLat K v ↔ ∃ c : ι → Bop K, (∀ i, ‖c i‖ < 1) ∧ ∑ i, op (c i) • v i = x := by
  simp only [openLat, ← map_comb, ← map_latticeInterior, Submodule.mem_map, mem_latticeInterior_cols_ball, comb_apply]

theorem openSpan_eq (a : Bop K) : openSpan a = opn (.span _ {a}) := by
  ext; rw [← Set.range_const (ι := Unit), ← openLat, mem_openLat, mem_openSpan, (Equiv.funUnique Unit _).exists_congr_left]; simp

@[simp] theorem span_latticeInterior (A : Submodule (UnitBallSubring₆ K) M) : Submodule.span (Bop K)ᵐᵒᵖ (opn A : Set M) = .span _ A :=
  (Submodule.span_mono (submoduleInterior_le A)).antisymm (Submodule.span_le.2 fun _ m => mem_span_iff_deep.2 ⟨_, deep_le_iff.1 (deep_le_latticeInterior one_pos) m⟩)

theorem relLength_latticeInterior_self (A : Submodule (UnitBallSubring₆ K) M) : relLength A (opn A) = 0 := length_eq_zero <| by
  rintro _ ⟨x, m, rfl⟩ c l
  exact (Submodule.Quotient.mk_eq_zero _).2 (mem_latticeInterior_iff_smul.2 ⟨_, l, x, m, rfl⟩)

@[simp] theorem relLength_latticeInterior_left (A B : Submodule (UnitBallSubring₆ K) M) : relLength (opn A) B = relLength A B :=
  (relLength_mono (submoduleInterior_le A) le_rfl).antisymm (by simpa [relLength_latticeInterior_self] using relLength_triangle A (opn A) B)

@[simp] theorem relLength_latticeInterior_right (A B : Submodule (UnitBallSubring₆ K) M) : relLength A (opn B) = relLength A B :=
  (relLength_mono le_rfl (submoduleInterior_le B)).antisymm' (by simpa [relLength_latticeInterior_self] using relLength_triangle A B (opn B))

@[simp] theorem realRelLength_latticeInterior_left (A B : Submodule (UnitBallSubring₆ K) M) : rlen (opn A) B = rlen A B := by simp [rlen]

@[simp] theorem realRelLength_latticeInterior_right (A B : Submodule (UnitBallSubring₆ K) M) : rlen A (opn B) = rlen A B := by simp [rlen]

theorem relLength_openSpan (a b : Bop K) : relLength (openSpan a) (openSpan b) = extendedLength a.lattice b.lattice := by simp [openSpan_eq, relLength_span]

theorem Shallow.of_le (h : A ≤ B) : Shallow A B := ⟨0, by simpa⟩

theorem Shallow.trans : Shallow A B → Shallow B C → Shallow A C := fun ⟨t, h⟩ ⟨s, k⟩ => ⟨s + t, deep_deep s t A ▸ (deep_mono le_rfl h).trans k⟩

protected theorem Shallow.sup : Shallow A C → Shallow B C → Shallow (A ⊔ B) C := fun ⟨s, h⟩ ⟨t, k⟩ =>
  ⟨max s t, (deep_sup ..).trans_le (sup_le ((deep_mono le_sup_left le_rfl).trans h) ((deep_mono le_sup_right le_rfl).trans k))⟩

protected theorem Shallow.inf : Shallow A B → Shallow A C → Shallow A (B ⊓ C) := fun ⟨s, h⟩ ⟨t, k⟩ =>
  ⟨max s t, le_inf ((deep_mono le_sup_left le_rfl).trans h) ((deep_mono le_sup_right le_rfl).trans k)⟩

theorem shallow_map {f : M →ₗ[UnitBallSubring₆ K] M'} {B} : Shallow (A.map f) B ↔ Shallow A (B.comap f) := by
  simp only [Shallow, ← map_deep, Submodule.map_le_iff_le_comap]

theorem shallow_latticeInterior (A : Submodule (UnitBallSubring₆ K) M) : Shallow A (opn A) := ⟨1, deep_le_latticeInterior one_pos⟩

theorem Shallow.relLength_ne_top (w : Shallow A B) (f : relLength A (deep 1 A) ≠ ⊤) : relLength A B ≠ ⊤ := by
  obtain ⟨t, w⟩ := w
  refine Bundles.relLength_ne_top ?_ le_rfl ((deep_mono (Nat.le_ceil t) le_rfl).trans w)
  induction ⌈t⌉₊ with
  | zero => simp
  | succ n h => exact relLength_ne_top_trans h (by rwa [Nat.cast_succ, ← deep_deep, relLength_deep])

end SteinbergRankThree.Bundles
