import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SectionLimits

noncomputable section

namespace FormsAsCovers.Blur.Flows
open GaussianFoundations.Laurent QuaternionForms Set Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open scoped Pointwise ENNReal

variable {K F σ : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] {d : ℕ} (X : Tower K F late σ d)

def spread (M : Set (UltraPower F late)) (V : Submodule (Values K)ᵐᵒᵖ X.AmbientFunctions) : Submodule (Values K)ᵐᵒᵖ X.AmbientFunctions := ⨆ f ∈ M, V.map (X.act f)

def length (V : Submodule (Values K)ᵐᵒᵖ X.AmbientFunctions) : ℝ := (Rk V ⊥).toReal

def size (M : Set (UltraPower F late)) (t : σ → ℝ) : ℝ := length X (spread X M (X.Γ t))

def Graded (M : Set (UltraPower F late)) : Prop := ∃ D, M ⊆ X.𝒜 D

structure IsIdeal (Z : Set (UltraPower F late)) : Prop where
  graded : Graded X Z
  copy (g : 𝔖) {f} : f ∈ Z → g • f ∈ Z

variable {X} {M N Y Z : Set (UltraPower F late)} {V W : Submodule (Values K)ᵐᵒᵖ X.AmbientFunctions} {D D' t t' : σ → ℝ} {f u : UltraPower F late} {c ε : ℝ}
local notation "R" => UltraPower F late

theorem mul_sec (m : M ⊆ X.𝒜 D) (n : N ⊆ X.𝒜 D') : M * N ⊆ X.𝒜 (D + D') := mul_subset_iff.2 fun _ x _ y => X.mul_mem (m x) (n y)

theorem one_sec : (1 : R) ∈ X.𝒜 0 := by simpa using X.const_mem 1

theorem pow_sec (m : M ⊆ X.𝒜 D) (k : ℕ) : M ^ k ⊆ X.𝒜 ((k : ℝ) • D) := by
  induction k with
  | zero => simpa using one_sec
  | succ k i => simpa [pow_succ, add_smul] using mul_sec i m

theorem Graded.mono (h : Graded X N) (l : M ⊆ N) : Graded X M := h.imp fun _ => l.trans

theorem Graded.mul : Graded X M → Graded X N → Graded X (M * N) | ⟨_, m⟩, ⟨_, n⟩ => ⟨_, mul_sec m n⟩

theorem IsIdeal.one : IsIdeal X 1 := ⟨⟨0, one_subset.2 one_sec⟩, by simp⟩

theorem IsIdeal.mul (y : IsIdeal X Y) (z : IsIdeal X Z) : IsIdeal X (Y * Z) :=
  ⟨y.1.mul z.1, by rintro g _ ⟨_, a, _, b, rfl⟩; exact ⟨_, y.copy g a, _, z.copy g b, (smul_mul' ..).symm⟩⟩

theorem IsIdeal.pow (z : IsIdeal X Z) (k : ℕ) : IsIdeal X (Z ^ k) := by
  induction k with
  | zero => exact .one
  | succ k i => exact pow_succ Z k ▸ i.mul z

theorem IsIdeal.image (z : IsIdeal X Z) (l : N ⊆ Z) (g : 𝔖) : (g • ·) '' N ⊆ Z := image_subset_iff.2 fun _ m => z.copy g (l m)

theorem le_spread (m : f ∈ M) : V.map (X.act f) ≤ spread X M V := le_iSup₂_of_le f m le_rfl

theorem spread_le_iff : spread X M V ≤ W ↔ ∀ f ∈ M, ∀ ξ ∈ V, f • ξ ∈ W := iSup₂_le_iff.trans (forall₂_congr fun _ _ => Submodule.map_le_iff_le_comap)

theorem mem_spread (m : f ∈ M) {ξ} (x : ξ ∈ V) : f • ξ ∈ spread X M V := le_spread m ⟨ξ, x, rfl⟩

theorem spread_mono (l : M ⊆ N) (k : V ≤ W) : spread X M V ≤ spread X N W := spread_le_iff.2 fun _ m _ x => mem_spread (l m) (k x)

theorem spread_mul : spread X (M * N) V = spread X M (spread X N V) := by
  have (f g : R) : X.act (f * g) = X.act f ∘ₗ X.act g := LinearMap.ext (mul_smul f g)
  simp only [spread, ← image2_mul, iSup_image2, Submodule.map_iSup, this, Submodule.map_comp]

theorem spread_single : spread X {f} V = V.map (X.act f) := iSup_singleton

theorem spread_le (m : M ⊆ X.𝒜 D) (l : V ≤ X.Γ t) : spread X M V ≤ X.Γ (D + t) := spread_le_iff.2 fun _ k _ x => m k _ _ (l x)

theorem size_nonneg : 0 ≤ size X M t := ENNReal.toReal_nonneg

theorem size_unit (h : IsUnit u) : size X ({u} * M) t = size X M t := by rw [size, spread_mul, spread_single, length, X.Rk_map h]; rfl

theorem size_range {ι : Type} (s : ι → R) : size X (range s) t = (Rk (X.image s fun _ => t) ⊥).toReal := by rw [size, spread, iSup_range]; rfl

theorem mul_comm_of (h : ∀ x ∈ M, ∀ y ∈ N, Commute x y) : M * N = N * M := (image2_congr h).trans (image2_swap ..)

theorem exists_scalar [NeZero d] (X : Tower K F late σ d) (p : Pos t) : ∃ u ∈ X.𝒜 t, IsScalar u := by
  obtain ⟨c, m⟩ := ((approx_pos p).mono fun _ => X.nonempty).choice
  exact ⟨_, X.scalar_mem m, isScalar_mk (m.mono fun _ => X.scalar)⟩

theorem len_pos (X : Tower K F late σ d) (p : Pos t) : 0 < X.len t := X.len_of_pos p ▸ mul_pos X.v_pos (Finset.prod_pos fun j _ => pow_pos (p j) d)

theorem len_smul (p : 0 ≤ c) : X.len (c • t) = c ^ (d * Fintype.card σ) * X.len t := by
  have (j : σ) : max (c * t j) 0 = c * max (t j) 0 := by rw [mul_max_of_nonneg _ _ p, mul_zero]
  simp [Tower.len, this, mul_pow, Finset.prod_mul_distrib, pow_mul, mul_left_comm]

theorem exists_copy (n : N.Finite) (m : M.Finite) : ∃ g : 𝔖, ∀ x ∈ N, ∀ y ∈ M, g • x ⫫ y := by
  have := n.to_subtype; have := m.to_subtype
  exact (exists_apart_copy (fun x : N => x.1) fun x : M => x.1).imp fun g a x i y j => ((a.apply ⟨x, i⟩).symm.apply ⟨y, j⟩).symm

variable [NeZero d]

theorem ne_top (l : V ≤ X.Γ t) : Rk V W ≠ ∞ := ne_top_of_le_ne_top (Rk_ne_top (X.fg_Γ t) W) (Rk.mono_left l)

theorem length_Γ : length X (X.Γ t) = X.len t := by rw [length, X.Rk_Γ, ENNReal.toReal_ofReal (X.len_nonneg t)]

theorem length_le (l : W ≤ X.Γ t) (h : Rk V W = 0) : length X V ≤ length X W :=
  ENNReal.toReal_mono (ne_top l) ((Rk.triangle V W ⊥).trans_eq (by rw [h, zero_add]))

theorem Graded.size_le (h : Graded X N) (l : M ⊆ N) : size X M t ≤ size X N t :=
  let ⟨_, n⟩ := h; length_le (spread_le n le_rfl) (Rk.eq_zero (spread_mono l le_rfl))

theorem size_le_len (m : M ⊆ X.𝒜 D) : size X M t ≤ X.len (D + t) := (length_le le_rfl (Rk.eq_zero (spread_le m le_rfl))).trans_eq length_Γ

theorem size_single (h : IsUnit u) : size X {u} t = X.len t := by rw [size, spread_single, length, X.Rk_map h]; exact length_Γ

theorem Graded.len_le (h : Graded X M) : (∃ u ∈ M, IsUnit u) → X.len t ≤ size X M t := fun ⟨_, m, u⟩ => (size_single u).ge.trans (h.size_le (singleton_subset_iff.2 m))

theorem length_spread_le (h : Graded X M) (fin : M.Finite) (l : V ≤ W) (k : W ≤ X.Γ t) :
    length X (spread X M W) ≤ length X (spread X M V) + M.ncard * (length X W - length X V) := by
  obtain ⟨D, m⟩ := h
  lift M to Finset R using fin
  have e : length X W - length X V = (Rk W V).toReal := by
    rw [length, ← Rk.add_of_le l bot_le, ENNReal.toReal_add (ne_top k) (ne_top (l.trans k)), length, add_sub_cancel_right]
  rw [e, ncard_coe_finset, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul, add_comm]
  refine ENNReal.toReal_le_add ((Rk.triangle _ (spread X M V) _).trans (add_le_add ?_ le_rfl)) (ENNReal.mul_ne_top (by simp) (ne_top k)) (ne_top (spread_le m (l.trans k)))
  exact (Rk.mono_left (Finset.sup_eq_iSup M _).ge).trans ((Rk.finsetSup_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun f m =>
    (Rk.anti_right (le_spread m)).trans (Rk.map_le ..)).trans_eq (nsmul_eq_mul ..)))

theorem size_mul_le (h : Graded X M) (fin : M.Finite) (y : Graded X Y) (l : N ⊆ Y) :
    size X (M * Y) t ≤ size X (M * N) t + M.ncard * (size X Y t - size X N t) := by
  obtain ⟨_, y⟩ := y
  simpa only [size, spread_mul] using length_spread_le h fin (spread_mono l le_rfl) (spread_le y le_rfl)

theorem exists_factors (z : Graded X Z) (y : Graded X Y) (l : c < size X (Z * Y) t) : ∃ M ⊆ Z, M.Finite ∧ c < size X (M * Y) t := by
  obtain neg | pos := lt_or_ge c 0
  · exact ⟨∅, empty_subset _, finite_empty, neg.trans_le size_nonneg⟩
  obtain ⟨D, sub⟩ := z.mul y
  rw [size, length, ← ENNReal.ofReal_lt_iff_lt_toReal pos (ne_top (spread_le sub le_rfl)), spread_mul] at l
  have mono : Monotone fun s : Finset R => spread X (s ∩ Z) (spread X Y (X.Γ t)) := fun _ _ l => spread_mono (inter_subset_inter_left _ l) le_rfl
  have le : spread X Z (spread X Y (X.Γ t)) ≤ ⨆ s : Finset R, spread X (s ∩ Z) (spread X Y (X.Γ t)) :=
    spread_le_iff.2 fun f m _ x => Submodule.mem_iSup_of_mem {f} (mem_spread (mem_inter (Finset.mem_coe.2 (Finset.mem_singleton_self f)) m) x)
  obtain ⟨s, l⟩ := lt_iSup_iff.1 (l.trans_le ((Rk.mono_left le).trans_eq (Rk.iSup_left mono.directed_le _)))
  refine ⟨s ∩ Z, inter_subset_right, s.finite_toSet.inter_of_left _, ?_⟩
  rwa [size, length, ← ENNReal.ofReal_lt_iff_lt_toReal pos (ne_top (spread_le ((mul_subset_mul_right inter_subset_right).trans sub) le_rfl)), spread_mul]

theorem Graded.exists_finite (z : Graded X Z) (l : c < size X Z t) : ∃ M ⊆ Z, M.Finite ∧ c < size X M t := by
  simpa only [mul_one] using exists_factors (c := c) (t := t) z IsIdeal.one.1 (by rwa [mul_one])

theorem size_congr (z : Graded X Z) (y : Graded X Y) (l : N ⊆ Y) (e : size X N t = size X Y t) : size X (Z * N) t = size X (Z * Y) t := by
  refine ((z.mul y).size_le (mul_subset_mul_left l)).antisymm (le_of_forall_lt fun c k => ?_)
  obtain ⟨M, sub, fin, k⟩ := exists_factors z y k
  refine k.trans_le ((size_mul_le (z.mono sub) fin y l).trans ?_)
  simpa [e] using (z.mul (y.mono l)).size_le (mul_subset_mul_right sub)

theorem size_shift (s : IsScalar u) : length X (spread X M (spread X {u} (X.Γ t))) = size X M t := by
  rw [← spread_mul, ← mul_comm_of (by rintro _ rfl f _; exact s.commute f)]; exact size_unit s.1

theorem Graded.size_mono (z : Graded X Z) (p : Pos (t - t')) : size X Z t' ≤ size X Z t := by
  obtain ⟨u, m, s⟩ := exists_scalar X p
  obtain ⟨D, z⟩ := z
  rw [← size_shift s]
  exact length_le (spread_le z le_rfl) (Rk.eq_zero (spread_mono le_rfl ((spread_le (singleton_subset_iff.2 m) le_rfl).trans_eq (by rw [sub_add_cancel]))))

theorem Graded.tendsto_size (z : Graded X Z) : Tendsto (size X Z) (𝓝[{t' | Pos (t - t')}] t) (𝓝 (size X Z t)) := by
  refine tendsto_order.2 ⟨fun c l => ?_, fun c l => eventually_nhdsWithin_of_forall fun _ p => (z.size_mono p).trans_lt l⟩
  obtain ⟨M, sub, fin, l⟩ := z.exists_finite l
  have : Continuous fun t' => size X M t - M.ncard * (X.len t - X.len t') := by fun_prop
  refine eventually_nhdsWithin_iff.2 (((this.tendsto t).eventually_const_lt (u := c) (by simpa)).mono fun t' l p => (l.trans_le ?_).trans_le (z.size_le sub))
  obtain ⟨u, m, s⟩ := exists_scalar X p
  have := length_spread_le (z.mono sub) fin ((spread_le (t := t') (singleton_subset_iff.2 m) le_rfl).trans_eq (congrArg _ (sub_add_cancel ..))) le_rfl
  rw [size_shift s, length_Γ, ← size, ← size, size_single s.1] at this
  linarith

variable [Serves K F]

theorem exists_swap (X : Tower K F late σ d) (fin : N.Finite) (g : 𝔖) : ∃ c : Rˣ, c.1 ∈ X.𝒜 0 ∧ c⁻¹.1 ∈ X.𝒜 0 ∧ ∀ z ∈ N, c * z = g • z * c := by
  obtain ⟨x, sub⟩ := countable_iff_exists_subset_range.1 fin.countable
  obtain ⟨_, ⟨c, rfl⟩, -, e⟩ := Serves.out (K := UltraPower K late) g ∅ x countable_empty nofun
  exact ⟨c.map (emb (UltraPower K late) R).toMonoidHom, X.const_mem _, X.const_mem _, fun z m => let ⟨i, k⟩ := sub m; k ▸ e i⟩

theorem isIdeal_sec (D) : IsIdeal X (X.𝒜 D) := ⟨⟨D, le_rfl⟩, fun g f m => by
  obtain ⟨c, a, b, e⟩ := exists_swap X (finite_singleton f) g
  simpa [e f rfl] using X.mul_mem (X.mul_mem a m) b⟩

theorem size_copy (fin : N.Finite) (g : 𝔖) : size X ((g • ·) '' N) t = size X N t := by
  obtain ⟨c, a, b, e⟩ := exists_swap X fin g
  have same : spread X {c.1} (X.Γ t) = X.Γ t := ((spread_le (singleton_subset_iff.2 a) le_rfl).trans_eq (by rw [zero_add])).antisymm fun ξ m => by
    simpa only [← mul_smul, c.mul_inv, one_smul, zero_add] using mem_spread (mem_singleton c.1) (b _ _ m)
  have : (g • ·) '' N * {c.1} = {c.1} * N := by rw [mul_singleton, singleton_mul, image_image]; exact (image_congr e).symm
  rw [← size_unit (M := N) c.isUnit, ← this, size, size, spread_mul, same]

theorem IsIdeal.exists_apart (y : IsIdeal X Y) (m : Graded X M) (fin : M.Finite) (fin' : Z.Finite) (l : c < size X (M * Y) t) :
    ∃ N ⊆ Y, (∀ T ⊆ Z, N * T = T * N) ∧ c < size X (M * N) t := by
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (sub_pos.2 l) M.ncard
  obtain ⟨N, sub, n, near⟩ := y.1.exists_finite (sub_lt_self (size X Y t) p)
  obtain ⟨g, a⟩ := exists_copy n fin'
  refine ⟨_, y.image sub g, fun T k => mul_comm_of (forall_mem_image.2 fun x i y j => (a x i y (k j)).commute), ?_⟩
  have := size_mul_le (t := t) m fin y.1 (y.image sub g)
  rw [size_copy n] at this
  nlinarith [M.ncard.cast_nonneg (α := ℝ)]

theorem IsIdeal.size_comm_le (y : IsIdeal X Y) (z : Graded X Z) : size X (Z * Y) t ≤ size X (Y * Z) t := le_of_forall_lt fun c l => by
  obtain ⟨M, sub, fin, l⟩ := exists_factors z y.1 l
  obtain ⟨N, n, e, l⟩ := y.exists_apart (z.mono sub) fin fin l
  exact l.trans_le (e M le_rfl ▸ (y.1.mul z).size_le (mul_subset_mul n sub))

theorem IsIdeal.size_comm (y : IsIdeal X Y) (z : IsIdeal X Z) : size X (Y * Z) t = size X (Z * Y) t := (z.size_comm_le y.1).antisymm (y.size_comm_le z.1)

end FormsAsCovers.Blur.Flows
