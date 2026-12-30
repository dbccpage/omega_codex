import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.PresentedSheaves
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.MatrixLowerBound
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Square

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Fixed
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Diagonal Square
open Grand.Variety (ev od)
open scoped ENNReal
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι 𝔎 ℒ : Type} [Fintype ι] [Group 𝔎] [Preorder ℒ] [OrderBot ℒ] (S : Square L n)
  (β : Set (Label n)) (A : ι → Set (Label n)) (C : ℝ)

structure IsCut : Prop where
  nonempty : Nonempty ι
  nonneg : 0 ≤ C
  union : ⋃ i, A i = β
  disjoint : Pairwise fun i j => Disjoint (A i) (A j)
  glues : S.Glues 1 C A
  partition : ∃ E σ χ, S.IsPartition β A E σ χ

structure IsPart (i : ι) (D : ℝ × ℝ) (σ χ : S.R) : Prop where
  mem : χ ∈ S.sec D
  self : S.Nearly (A i) 1 0 (σ - χ)
  other {j : ι} : j ≠ i → S.Nearly (A j) 1 0 χ

variable {S β A C} {D E : ℝ × ℝ} {σ χ s : S.R} {i : ι}

theorem isCut {𝓒 : Cells n 𝔎 ℒ} (h : 𝓒.IsSmall S C) (l) : IsCut S (𝓒.set ⊥) (𝓒.coset l) C := by
  have spec : ∀ g ∈ 𝓒.cell ⊥, ∃! i, (𝓒.rep l i).1⁻¹ * g ∈ 𝓒.cell l := (𝓒.exists_reps l).choose_spec
  unfold Cells.coset; generalize 𝓒.rep l = c at spec
  obtain ⟨k, -, e, -⟩ := 𝓒.cosets (bot_le (a := l))
  revert c; rw [e, 𝓒.index_bot, one_mul]; intro c spec
  have mem {i g} (m : (c i).1⁻¹ * g ∈ 𝓒.cell l) : g ∈ 𝓒.cell ⊥ := by simpa using (𝓒.cell ⊥).mul_mem (c i).2 (𝓒.anti bot_le m)
  have cover : ⋃ i, {h | (c i).1⁻¹ * h ∈ 𝓒.cell l} = 𝓒.cell ⊥ := (Set.iUnion_subset fun _ _ => mem).antisymm fun g m => Set.mem_iUnion.2 (spec g m).exists
  obtain ⟨E, -, p⟩ := h.partition (g := fun i => (c i, 1)) (l' := l) (l := ⊥) (by simpa [Cells.shift] using cover) fun i j ne => Set.disjoint_left.2 fun g a b => by
    simp only [Cells.shift, mul_one] at a b; exact ne ((spec g (mem a)).unique a b)
  exact ⟨inferInstance, h.nonneg, by simp only [Cells.set, Cells.box, ← cover, Set.image_iUnion, Set.iUnion_mul],
    fun i j ne => 𝓒.disjoint_box (.inl (Set.disjoint_left.2 fun g a b => ne ((spec g (mem a)).unique a b))), h.glues c fun i j m => (spec _ (c j).2).unique m (by simp),
    E, by simpa [Cells.shift] using p⟩

theorem nearly_iUnion {θ ε} (h : ∀ i, S.Nearly (A i) θ ε s) : S.Nearly (⋃ i, A i) θ ε s := by
  simpa using (Set.finite_univ (α := ι)).induction_on _ (motive := fun Z _ => S.Nearly (⋃ i ∈ Z, A i) θ ε s) (by simpa using .empty) fun {i _} _ _ k => by simpa using (h i).union k

theorem theta_copy (g : Laurent.Sym) (D) : g • S.theta D = S.theta D := by simp only [theta, smul_mul', ← map_smul, S.Θ_scalar]

theorem theta_move (J D) : QuaternionForms.moveHom J (S.theta D) = S.theta D := theta_copy ..

theorem theta_comm (D s) : Commute (S.theta D) s := (Apart.of_fixed (theta_copy · D)).commute

theorem theta_unit (D) : IsUnit (S.theta D) := isUnit_iff_exists.2 ⟨S.theta (-D), by simp [theta_mul, theta_zero]⟩

theorem len_eq (dim : S.d ≠ 0) (D : ℝ × ℝ) : S.G (S.Γ D) ⊥ = .ofReal (S.vol * max D.1 0 ^ S.d * max D.2 0 ^ S.d) := by
  obtain h | h := le_or_gt D.2 0
  exacts [by simp [len_eq_zero dim h, h, dim], by rw [max_eq_left h.le]; exact len_Γ dim _ h]

namespace IsPart
variable (h : IsPart S A i D σ χ)
include h
omit [Fintype ι]

theorem mul_left (m : s ∈ S.sec E) : IsPart S A i (E + D) (s * σ) (s * χ) :=
  ⟨S.mul_mem m h.mem, mul_sub s σ χ ▸ h.self.mul_left (S.poly_mem m), fun ne => (h.other ne).mul_left (S.poly_mem m)⟩

theorem mul_right (m : s ∈ S.sec E) : IsPart S A i (D + E) (σ * s) (χ * s) :=
  ⟨S.mul_mem h.mem m, sub_mul σ χ s ▸ h.self.mul_right (S.poly_mem m), fun ne => (h.other ne).mul_right (S.poly_mem m)⟩

theorem move (J) : IsPart S A i D (QuaternionForms.moveHom J σ) (QuaternionForms.moveHom J χ) := ⟨Square.move_mem h.mem J, by rw [← map_sub]; exact h.self.move J, fun ne => (h.other ne).move J⟩

end IsPart

namespace IsCut
variable (h : IsCut S β A C) (pure : S.IsPure)
include h pure

theorem le_sum (D) : S.colength β D ≤ ∑ i, S.colength (A i) D := by
  obtain ⟨_, _, _, p⟩ := h.partition
  have := h.nonempty
  simp only [colength_eq]; exact (S.G.triangle ..).trans ((add_le_add (S.G.iInf_le_sum ..) (p.inf_eq_zero pure D).le).trans_eq (add_zero _))

theorem sum_le (large : (C, C) ≤ D) : ∑ i, S.colength (A i) D ≤ S.colength β ((C, C) + D) := by
  have ideal (A D) : S.ideal A 1 D = S.space₂.ideal S.Γ (S.rels A) D := (ideal_rels S.space₂ ..).symm
  refine le_of_eq_of_le ?_ ((S.G.triangle _ _ (.pi .univ fun i => S.ideal (A i) 1 ((C, C) + D))).trans ((add_le_add (h.glues D large).le ?_).trans (zero_add _).le))
  · simp only [S.G.pi, ← pure (IsDenom.theta (S := S) (D := (C, C)) ⟨h.nonneg, h.nonneg⟩) _ D]
    simp [Space₂.excess, Space₂.ideal_singleton, ideal, im]
  rw [S.G.sup_self, S.G.map_left, colength_eq]
  exact S.G.anti_right fun _ m i _ => (ideal ..).ge (S.space₂.ideal_mono (rels_mono (h.union ▸ Set.subset_iUnion A i)) m)

variable (solves : S.Solves)
include solves

theorem exists_part (i) {e η : ℝ} (p : 0 < e) (q : 0 < η) : ∃ τ ∈ S.sec (e, e), 1 - η ≤ ‖τ‖ ∧ ∃ χ, IsPart S A i ((C, C) + (C, C) + (e, e)) (S.theta ((C, C) + (C, C)) * τ) χ := by
  obtain ⟨E, σ, χ, part⟩ := h.partition
  have := h.nonempty; have := S.vol_pos
  set D := (C, C) + (C, C) + (e, e) with hD
  let U j := ⋃ _ : j ≠ i, A j
  have part' : S.IsPartition (⋃ j, U j) U E σ χ := ⟨part.denom, fun j => ⟨(part.mem j).1, (part.mem j).2.subset fun g m => by
    obtain ⟨k, ne, x⟩ := Set.mem_iUnion₂.1 m.1
    exact ⟨h.union ▸ Set.mem_iUnion_of_mem k x, fun y => m.2 (Set.mem_iUnion.2 ⟨fun e => (h.disjoint ne).notMem_of_mem_left x (e ▸ y), y⟩)⟩⟩, part.sum⟩
  have ideal (A D) : S.ideal A 1 D = S.space₂.ideal S.Γ (S.rels A) D := (ideal_rels S.space₂ ..).symm
  have θ := (IsDenom.theta (S := S) (D := (C, C)) ⟨h.nonneg, h.nonneg⟩).mem
  have key : S.G (S.im (S.theta ((C, C) + (C, C))) (e, e)) (S.space₂.ideal S.Γ (S.rels (A i)) D ⊔ ⨅ j, S.space₂.ideal S.Γ (S.rels (U j)) D) = 0 := by
    classical
    have glue := h.glues ((C, C) + (e, e)) (le_add_of_nonneg_right ⟨p.le, p.le⟩)
    rw [← add_assoc] at glue
    refine bot_unique ((S.G.anti_right ?_).trans ((S.G.map_left (.single _ (fun _ => S.Amb) i) ..).ge.trans ((S.G.mono_left ?_).trans glue.le)))
    · intro ξ m
      obtain ⟨_, ⟨u, x, rfl⟩, v, y, e⟩ := Submodule.mem_sup.1 m
      refine Submodule.mem_sup.2 ⟨v i, (ideal ..).le (y i trivial), u, (Submodule.mem_iInf _).2 fun j => ?_, by simpa [add_comm] using congrFun e i⟩
      obtain rfl | ne := eq_or_ne j i
      · exact Submodule.mem_iSup_of_mem (0, 1) (Submodule.mem_iSup_of_mem ⟨S.one_mem, by simpa [U] using .empty⟩ ⟨u, by simpa only [sub_zero] using! x, one_smul ..⟩)
      simpa [U, ne, ideal, eq_neg_of_add_eq_zero_left (show u + v j = 0 by simpa [ne] using congrFun e j)] using! y j trivial
    rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩ j -
    obtain rfl | ne := eq_or_ne j i
    exacts [⟨_, S.smul_mem θ m, by simp [smul_smul, theta_mul]⟩, by simp [ne]]
  replace key := S.G.zero_trans key (bot_unique ((S.G.sup_sup ..).trans (add_eq_zero.2 ⟨S.G.self _, part'.inf_eq_zero pure D⟩).le))
  rw [Space₂.ideal, Space₂.ideal, ← iSup_union, iSup_subtype'] at key
  obtain ⟨Z, near⟩ := exists_finset_near S.G (Square.ne_top (im_le (theta_mul (S := S) .. ▸ S.mul_mem θ θ) _)) (key.trans_lt (ENNReal.ofReal_pos.2 (show 0 < η * (S.vol * (e * e) ^ S.d) by positivity)))
  obtain ⟨τ, m, large, c, mem, eq⟩ := solves.solve (g := fun p : Z => p.1.1.2) (D := fun p => D - p.1.1.1) p p q.le near.le
  refine ⟨τ, m, large, eq ▸ Finset.sum_induction _ (∃ χ, IsPart S A i D · χ) (fun _ _ ⟨a, x⟩ ⟨b, y⟩ => ⟨a + b, add_mem x.mem y.mem, by
    simpa [add_sub_add_comm] using x.self.add y.self, fun ne => by simpa using (x.other ne).add (y.other ne)⟩) ⟨0, zero_mem _, .of_norm (by simp), fun _ => .of_norm (by simp)⟩ fun p _ => ?_⟩
  obtain x | x := p.1.2
  · exact ⟨0, zero_mem _, by simpa using x.2.mul_right (S.poly_mem (mem p)), fun _ => .of_norm (by simp)⟩
  exact ⟨_, by simpa using S.mul_mem x.1 (mem p), .of_norm (by simp), fun ne => (x.2.mul_right (S.poly_mem (mem p))).subset (Set.subset_iUnion₂ (s := fun j (_ : j ≠ i) => A j) _ ne)⟩

theorem exists_parts (Z : Finset ι) {e η : ℝ} (p : 0 < e) (q : 0 < η) : ∃ τ ∈ S.sec (e, e), 1 - η ≤ ‖τ‖ ∧
    ∀ i ∈ Z, ∃ χ, IsPart S A i ((C, C) + (C, C) + (e, e)) (S.theta ((C, C) + (C, C)) * τ) χ := by
  induction Z using Finset.cons_induction generalizing e η with
  | empty => exact ⟨_, (IsDenom.theta (D := (e, e)) ⟨p.le, p.le⟩).mem, by rw [isUnit_iff_rank.1 (theta_unit _)]; linarith, by simp⟩
  | cons i Z _ k =>
    obtain ⟨τ, m, l, k⟩ := k (half_pos p) (half_pos q)
    obtain ⟨τ', m', l', χ, k'⟩ := h.exists_part pure solves i (half_pos p) (half_pos q)
    refine ⟨ev τ * od τ', by simpa using! S.mul_mem (Square.move_mem m _) (Square.move_mem m' _), ?_, (Finset.forall_mem_cons ..).2 ⟨⟨ev τ * od χ, ?_⟩, fun j x => ?_⟩⟩
    · rw [((Variety.lies_ev τ).apart (Variety.lies_range_odd_oddEmbedding τ') Variety.disjoint_halves).rank_mul, Variety.norm_hom, Variety.norm_hom]
      nlinarith [mul_nonneg (sub_nonneg.2 (rank_le_one τ)) (sub_nonneg.2 (rank_le_one τ'))]
    · convert! (k'.move TestsBoundedBy.odd).mul_left (Square.move_mem m TestsBoundedBy.even) using 1
      · ext <;> simp <;> ring
      rw [map_mul, theta_move]; exact (theta_comm ..).left_comm _
    obtain ⟨χ, k⟩ := k j x
    refine ⟨ev χ * od τ', ?_⟩
    convert! (k.move TestsBoundedBy.even).mul_right (Square.move_mem m' TestsBoundedBy.odd) using 1
    · ext <;> simp <;> ring
    rw [map_mul, theta_move, mul_assoc]; rfl

theorem exists_partition {s : ℝ} (lt : C + C < s) {𝓔 : Set (ℝ × ℝ)} (fin : 𝓔.Finite) {Δ} (small : ∀ D ∈ 𝓔, s < D.1 ∧ s < D.2 ∧ S.colength β ((C, C) + D) < S.colength β (D - (s, s)) + Δ) :
    ∃ (σ : S.R) (χ : ι → S.R), od σ ∈ S.sec (s, s) ∧ (∀ i, IsPart S A i (s, s) (od σ) (od (χ i))) ∧ ∀ D ∈ 𝓔,
      S.space₂.excess {(0, 1)} ({((s, s), od σ)} ∪ S.rels β) D ≤ Δ ∧ ∑ i, S.space₂.excess {(0, 1)} ({((s, s), od σ)} ∪ S.rels (A i)) D ≤ Δ := by
  let loss (D : ℝ × ℝ) (e : ℝ) := ENNReal.ofReal (S.vol * ((e + (D.1 - s)) * (e + (D.2 - s))) ^ S.d - (1 - e) * (S.vol * ((D.1 - s) * (D.2 - s)) ^ S.d))
  obtain ⟨e, e0, le, tiny⟩ := ((eventually_lt_nhds (sub_pos.2 lt)).and (fin.eventually_all.2 fun D m =>
    ((ENNReal.Tendsto.const_mul (a := Fintype.card ι) ((show Continuous (loss D) from ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0) (by simp)).const_add
      (S.colength β ((C, C) + D))).eventually_le_const (u := S.colength β (D - (s, s)) + Δ) (by simpa [loss] using (small D m).2.2))).exists_gt
  obtain ⟨τ, m, large, parts⟩ := h.exists_parts pure solves .univ e0 e0
  choose χ part using fun i => parts i (Finset.mem_univ i)
  have := h.nonneg; have := h.nonempty
  have θ := IsDenom.theta (S := S) (D := (s - e, s - e)) ⟨by simp; linarith, by simp; linarith⟩
  have mτ : od τ ∈ S.sec (e, e) := Square.move_mem m _
  have eq : od (S.theta (s - e, s - e) * τ) = S.theta (s - e, s - e) * od τ := by rw [map_mul, od, theta_move]
  refine ⟨S.theta (s - e, s - e) * τ, fun i => S.theta (s - (C + C) - e, s - (C + C) - e) * χ i, by rw [eq]; simpa using S.mul_mem θ.mem mτ, fun i => .move ?_ _, fun D mD => ?_⟩
  · convert (part i).mul_left (IsDenom.theta (D := (s - (C + C) - e, s - (C + C) - e)) ⟨(sub_pos.2 le).le, (sub_pos.2 le).le⟩).mem using 1
    · ext <;> simp <;> ring
    rw [← mul_assoc, theta_mul]; congr 2; ext <;> simp <;> ring
  obtain ⟨p₁, p₂, -⟩ := small D mD
  have q₁ := sub_pos.2 p₁; have q₂ := sub_pos.2 p₂; have := S.vol_pos
  have key (A) : S.space₂.excess {(0, 1)} ({((s, s), S.theta (s - e, s - e) * od τ)} ∪ S.rels A) D + S.colength A (D - (s, s)) ≤ S.colength A D + loss D e := by
    have deg : (s - e, s - e) + ((e, e) + (D - (s, s))) = D := by ext <;> simp <;> ring
    have a : S.G (S.Γ ((e, e) + (D - (s, s)))) (S.im (od τ) (D - (s, s))) ≤ loss D e := by
      refine (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ((add_le_add le_rfl (solves.rank (od τ) q₁ q₂)).trans
        ((S.G.add_of_le (im_le mτ (D - (s, s))) bot_le).trans (S.len_eq (add_pos e0 q₁) (add_pos e0 q₂))).le)).trans ?_
      rw [← ENNReal.ofReal_sub _ (by positivity), Variety.norm_hom]; simp only [loss, Prod.fst_sub, Prod.snd_sub]; gcongr
    have b := pure θ A ((e, e) + (D - (s, s)))
    have c := im_le θ.mem ((e, e) + (D - (s, s)))
    rw [Space₂.excess, Space₂.ideal_singleton, add_sub_cancel_left, deg] at b
    rw [deg] at c
    grw [pure.mono A (le_add_of_nonneg_left (a := D - (s, s)) (b := (e, e)) ⟨e0.le, e0.le⟩), ← b, colength_eq, ← a]
    conv_rhs => rw [← sup_eq_right.2 c, S.G.sup_left, add_assoc, add_comm]
    refine add_le_add ((S.G.triangle _ (S.im (S.theta (s - e, s - e)) ((e, e) + (D - (s, s))) ⊔ S.space₂.ideal S.Γ (S.rels A) D) _).trans
      (add_le_add (S.G.mono_left (S.space₂.isSub_Γ.ideal_le (Set.singleton_subset_iff.2 S.one_mem))) ?_)) le_rfl
    rw [Space₂.ideal_union, Space₂.ideal_singleton]
    refine (S.G.sup_sup ..).trans ((add_le_add (le_trans (S.G.anti_right ?_) (S.G.map_le (DistribSMul.toLinearMap _ _ (S.theta (s - e, s - e))) ..)) (S.G.self _).le).trans_eq (add_zero _))
    rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩; exact ⟨ξ, m, mul_smul ..⟩
  have up := h.sum_le pure (D := D) ⟨by simp; linarith, by simp; linarith⟩
  have ne : S.colength β (D - (s, s)) ≠ ∞ := colength_eq.trans_ne (Square.ne_top le_rfl)
  rw [eq]; constructor <;> refine ENNReal.le_of_add_le_add_left ne (le_trans ?_ (tiny D mD)) <;> rw [add_comm]
  · exact (key β).trans (add_le_add ((h.le_sum pure D).trans up) (le_mul_of_one_le_left' (Nat.one_le_cast.2 Fintype.card_pos)))
  grw [h.le_sum pure, ← Finset.sum_add_distrib, Finset.sum_le_sum fun i _ => key (A i), Finset.sum_add_distrib, up]; simp

end IsCut

theorem exists_sharp (S : Square L n) {k c : ℝ} (pk : 0 ≤ k) (pos : 0 < c) : ∃ κ₀ < (1 : ℝ), ∀ ⦃K β ρ κ⦄, S.IsSharp K β ρ κ → 0 < ρ → κ₀ ≤ κ → ∀ C ≥ (0 : ℝ), ∀ s : ℝ, ∀ᶠ b : ℝ in atTop,
    ∀ D ∈ Set.Icc (b, b) (k * b, k * b), S.colength β ((C, C) + D) < S.colength β (D - (s, s)) + .ofReal (ρ * (c * b ^ S.d)) := by
  obtain ⟨x, x1, x0, lt⟩ := ((eventually_gt_nhds one_pos).and ((show ContinuousAt (fun x : ℝ => |x⁻¹ * (x⁻¹ * x⁻¹) ^ S.d - (x * x) ^ S.d| * (2 * k) ^ S.d) 1 by
    fun_prop (disch := norm_num)).eventually_lt_const (u := c) (by simpa))).exists_lt
  refine ⟨x, x1, fun K β ρ κ h ρ0 le C C0 s => ?_⟩
  obtain ⟨t, low⟩ := h.lower
  have inv := (one_lt_inv₀ x0).2 x1
  have κ0 := x0.trans_le le
  filter_upwards [eventually_forall_ge_atTop.2 (h.upper _ (lt_mul_of_one_lt_right ρ0 inv)), eventually_gt_atTop 0, eventually_ge_atTop (t + s), eventually_ge_atTop s,
    eventually_ge_atTop (C / (x⁻¹ - 1)), eventually_ge_atTop ((2 * s + t) / (1 - x))] with b up b0 bt bs big big' ⟨u, v⟩ ⟨⟨(u₁ : b ≤ u), (v₁ : b ≤ v)⟩, (u₂ : u ≤ _), (v₂ : v ≤ _)⟩
  rw [div_le_iff₀ (by linarith)] at big big'
  obtain ⟨T, low, rank⟩ := ((low (u - s - t) (by linarith) (v - s) (by linarith) {(0, 1)} (Set.singleton_subset_iff.2 S.one_mem) _ rels_subset subset_rfl ((u, v) - (s, s))
    (by simp)).and h.rank).exists
  have u0 := b0.trans_le u₁; have v0 := b0.trans_le v₁
  refine (up (C + v) (by linarith) (C + u) (by linarith)).trans_lt (lt_of_lt_of_le ?_ (add_le_add low le_rfl))
  have a : C + v + (C + u) / κ ≤ x⁻¹ * x⁻¹ * (u + v) := by
    grw [← le, mul_assoc, ← show u + v + 2 * C ≤ x⁻¹ * (u + v) by nlinarith, div_eq_inv_mul]; nlinarith
  have a' : x * x * (u + v) ≤ v - s + κ * (u - s - t) := by
    grw [mul_assoc, show x * (u + v) ≤ v - s + (u - s - t) by nlinarith]; nlinarith
  grw [rank, a, ← a', ← ENNReal.ofReal_mul' ρ0.le, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_ofReal_iff (by positivity), mul_pow, mul_pow _ (u + v)]
  have : (x⁻¹ * (x⁻¹ * x⁻¹) ^ S.d - (x * x) ^ S.d) * (u + v) ^ S.d < c * b ^ S.d := by
    grw [le_abs_self (_ - _), show u + v ≤ 2 * k * b by dsimp only at u₂ v₂; linarith, mul_pow _ b, ← mul_assoc]; gcongr
  nlinarith

end FormsAsCovers.Blur.ModuleRanks.Fixed
