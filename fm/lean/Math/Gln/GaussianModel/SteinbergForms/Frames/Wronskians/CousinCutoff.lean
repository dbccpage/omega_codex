import Gln.GaussianModel.SteinbergForms.HalfSpace.Ideals.LocallyNef
import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Main

noncomputable section
namespace SteinbergForms.Lam.Wronskian
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Hs Function Filter Set
open SteinbergRankThree.Half.Ideals (add_le inv_lt ell_ne inv_mul_le)
open SteinbergRankThree (AdicField)
open scoped NNReal
variable [SteinbergRankThree.Datum] {m : ℕ} {P ι : Type} [Leaf P] [Fintype ι] {𝕜 : Coef} {Y A : Set P} {φ : ι → P → Hs m} {𝓡 : Finset (P → ℝ≥0)}

variable (φ A) in
def around : Set P := {z | ∃ y ∈ A, ∀ j, spread (φ j y) (φ j z) ≤ ℓ ^ 8}

omit [Leaf P] [Fintype ι] in
theorem subset_around : A ⊆ around A φ := fun z a => ⟨z, a, by simp [one_le_pow₀ one_lt_ell.le]⟩

theorem glue_two (d : Domain 𝕜 Y) (f : ∀ j, IsFn 𝕜 (φ j)) (h : ∀ ρ ∈ 𝓡, NefOn 𝕜 Y ρ) : ∃ C ≥ (1 : ℝ≥0),
    ∀ σ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ k : ℕ, ∀ u ∈ Sec 𝕜 (Y ∩ around A φ) (ℓ ^ k * σ ·), ∀ v ∈ Sec 𝕜 (Y \ A) (ℓ ^ k * σ ·),
      (∀ z ∈ Y ∩ around A φ, z ∉ A → ‖u z - v z‖₊ ≤ σ z) → ∃ g, g - u ∈ Sec 𝕜 (Y ∩ A) (C * σ ·) ∧ g - v ∈ Sec 𝕜 (Y \ A) (C * σ ·) := by
  classical
  obtain ⟨α, _, θ, c, l⟩ := exists_unitCover d f
  generalize (fun z => ∏ j, canon (φ j z) ^ peakDeg m) = ω at c
  obtain ⟨n, glue⟩ := (d.glue h c.isFn c.isInv c.ne_zero c.sup_eq inv_lt).exists
  obtain ⟨b, B⟩ := (eventually_between d ((Koszul.nefOn_of_sup c.isFn c.sup_eq).pow n) fun z y =>
    pow_pos ((c.exists_eq z y).elim fun i e => e ▸ nnnorm_pos.2 (c.ne_zero i z)) n).exists
  have L := ell_pos
  refine ⟨ℓ ^ (2 * b), one_le_pow₀ one_lt_ell.le, fun σ s k u U v V w => ?_⟩
  let F (i) := if (c.part i ∩ A).Nonempty then u else v
  have fn (i) : IsFn 𝕜 fun z => (ℓ : Cl) ^ (k + b) * F i z := ((isFn_natCast ℓ).pow _).mul (by unfold F; split_ifs; exacts [U.1, V.1])
  have near {i z} (a : (c.part i ∩ A).Nonempty) (p : z ∈ c.part i) : z ∈ Y ∩ around A φ := ⟨p.1, a.imp fun y q => ⟨q.2, l i y q.1 z p⟩⟩
  have scale {x : Cl} {z e} (y : z ∈ Y) (l : (ℓ : ℝ≥0)⁻¹ ^ k * ‖x‖₊ ≤ e) : ‖ℓ ^ (k + b) * x‖₊ ≤ e * (ω ^ n) z := by
    grw [← l, ← (B z y).1, nnnorm_mul, nnnorm_pow, nnnorm_ell, pow_add, mul_right_comm]
  obtain ⟨g, ⟨G, -⟩, N⟩ := glue σ s k (fun i z => ℓ ^ (k + b) * F i z) (fun i => ⟨fn i, fun z p => scale p.1 (by
      rw [inv_pow, inv_mul_le_iff₀ (by positivity)]; unfold F; split_ifs with a
      exacts [U.2 z (near a p), V.2 z ⟨p.1, fun x => a ⟨z, p, x⟩⟩])⟩)
    fun i j => ⟨(fn i).sub (fn j), fun z ⟨p, q⟩ => by
      rw [Pi.sub_apply, ← mul_sub]
      refine (scale p.1 (mul_le_mul' le_rfl ?_)).trans_eq (mul_assoc _ (σ z) _)
      unfold F; split_ifs with a e e
      exacts [by simp, w z (near a p) fun x => e ⟨z, q, x⟩, by rw [← nnnorm_neg, neg_sub]; exact w z (near e q) fun x => a ⟨z, p, x⟩, by simp]⟩
  have key {z} (y : z ∈ Y) : ∃ i, z ∈ c.part i ∧ ‖g z / ℓ ^ (k + b) - F i z‖₊ ≤ ℓ ^ (2 * b) * σ z := (c.exists_eq z y).imp fun i (e : _ = _) =>
    ⟨⟨y, (inv_mul_le _).trans e.ge⟩, by
      have a := (B z y).2
      rw [inv_pow, inv_mul_le_one₀ (by positivity)] at a
      rw [div_sub' (pow_ne_zero _ ell_ne), nnnorm_div, nnnorm_pow, nnnorm_ell, div_le_iff₀ (by positivity)]
      refine ((N i).2 z ⟨y, by simp [e]⟩).trans ?_
      grw [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, a]; apply le_of_eq; simp only [inv_pow]; field_simp; ring⟩
  have G : IsFn 𝕜 (g · / (ℓ : Cl) ^ (k + b)) := by is_fn
  refine ⟨_, ⟨G.sub U.1, fun z ⟨y, a⟩ => ?_⟩, G.sub V.1, fun z ⟨y, a⟩ => ?_⟩ <;> obtain ⟨i, p, l⟩ := key y <;> unfold F at l <;> split_ifs at l with e
  exacts [l, (e ⟨z, p, a⟩).elim, (congrArg _ (sub_add_sub_cancel ..)).ge.trans
    (add_le l (le_mul_of_one_le_of_le (one_le_pow₀ one_lt_ell.le) (w z (near e p) a))), l]

theorem exists_remainders {α β τ : P → ℝ≥0} (d : Domain 𝕜 Y) (a : NefOn 𝕜 Y α) (b : NefOn 𝕜 Y β) (e : α ⊔ β = τ) (p : ∀ z, 0 < τ z) {f : P → Cl}
    (h : IsFn 𝕜 f) {ε : ℝ≥0} (q : 0 < ε) :
    ∃ k : ℕ, ∃ u ∈ Sec 𝕜 Y (ℓ ^ k * α ·), ∃ v ∈ Sec 𝕜 Y (ℓ ^ k * β ·), ∀ z ∈ Y, ‖u z - v z - f z‖₊ ≤ ε * τ z := by
  classical
  obtain ⟨⟨B, up⟩, c, r, low⟩ := And.intro (d.exists_le h.nefOn) (d.exists_pos (e ▸ a.sup b) fun z _ => p z)
  obtain ⟨⟨s, S, x⟩, t, T, y⟩ := And.intro a b
  have L := ell_pos
  have E : EqOn (maxNorm (s ∪ t)) τ Y := fun z m => by rw [← e, Pi.sup_apply, ← x m, ← y m]; exact Finset.sup_union
  obtain ⟨n, G⟩ := (d.generate (𝓡 := {fun _ => (ℓ : ℝ≥0)}) (τ := 1) (by simpa using Nef.ell (𝕜 := 𝕜) (P := P) 1 d.choose |>.subset (by
    obtain ⟨_, -, e⟩ := d.choose_spec; exact e.le.trans (sep_subset ..))) (Finset.forall_mem_union.2 ⟨S, T⟩) E ⟨1, by rintro _ ⟨_, _, rfl⟩; rfl⟩).exists
  obtain ⟨j, J⟩ := pow_unbounded_of_one_lt (B / c ^ (n + 1)) one_lt_ell
  obtain ⟨D, hi⟩ := d.exists_le ((e ▸ a.sup b).pow n)
  obtain ⟨k, l⟩ := pow_unbounded_of_one_lt (ℓ ^ j * D) one_lt_ell
  have bd {z} (m : z ∈ Y) : ℓ ^ j * τ z ^ n ≤ ℓ ^ k := (mul_le_mul' le_rfl (hi z m)).trans l.le
  obtain ⟨g, m, w, W, rfl⟩ := Submodule.mem_sup.1 (G _ (pow_mem (Submonoid.subset_closure (Finset.mem_singleton_self _)) j) 1 (ε / ℓ ^ k) (by positivity)
    ⟨h, fun z m => by simp only [Pi.mul_apply, Pi.pow_apply, one_mul]; grw [← J, ← low z m, up z m, div_mul_cancel₀ _ (by positivity)]⟩)
  have sp : Submodule.span 𝕜.int ↑(s ∪ t) ≤ Sec 𝕜 Y α ⊔ Sec 𝕜 Y β := Submodule.span_le.2 (Finset.forall_mem_union.2
    ⟨fun f m => Submodule.mem_sup_left ⟨S f m, fun z r => x r ▸ Finset.le_sup (f := fun g : P → Cl => ‖g z‖₊) m⟩,
      fun f m => Submodule.mem_sup_right ⟨T f m, fun z r => y r ▸ Finset.le_sup (f := fun g : P → Cl => ‖g z‖₊) m⟩⟩)
  have mu (ρ) : Sec 𝕜 Y ρ * Sec 𝕜 Y (1 * (fun _ => (ℓ : ℝ≥0)) ^ j * τ ^ n) ≤ Sec 𝕜 Y (ℓ ^ k * ρ ·) := Submodule.mul_le.2 fun f a g b =>
    Sec_mono le_rfl (fun z m => by grw [← bd m]; simp [mul_comm]) (mul_mem_Sec a b)
  rw [Submodule.pow_one] at m
  grw [sp, Submodule.sup_mul, mu α, mu β] at m
  obtain ⟨u, U, v, V, rfl⟩ := Submodule.mem_sup.1 m
  refine ⟨k, u, U, -v, neg_mem V, fun z m => (le_of_eq (by simp)).trans ((W.2 z m).trans ?_)⟩
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, one_mul, pow_succ, ← mul_assoc, smul_eq_mul]
  grw [mul_assoc (_ / _), bd m, div_mul_cancel₀ _ (by positivity)]

variable (A φ) in
structure Parted (α β : P → ℝ≥0) : Prop where
  left_le (z) : α z ≤ 1
  right_le (z) : β z ≤ 1
  left {z} : z ∉ A → α z = 1
  right {z} : z ∈ around A φ → β z = 1

theorem exists_cutoff (d : Domain 𝕜 Y) (f : ∀ j, IsFn 𝕜 (φ j)) (h : ∀ ρ ∈ 𝓡, NefOn 𝕜 Y ρ) : ∃ C : ℝ≥0, ∀ σ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)),
    ∀ {τ α β ρ : P → ℝ≥0}, EqOn (τ * α * β) σ Y → Parted A φ α β → NefOn 𝕜 Y (τ * α) → NefOn 𝕜 Y (τ * β) → (∀ z, 0 < τ z) → (∀ z ∈ around A φ, ρ z ≤ τ z) →
      ∀ ε > 0, ∀ f ∈ Sec 𝕜 Y ρ, ∃ u ∈ Sec 𝕜 Y fun z => C * (τ z * β z), ∃ v ∈ Sec 𝕜 Y fun z => C * ((ρ z ⊔ τ z) * α z), ∀ z ∈ Y, ‖u z + v z - f z‖₊ ≤ ε := by
  obtain ⟨C, o, G⟩ := glue_two (A := A) d f h
  refine ⟨C, fun σ s τ α β ρ e x a b p l ε q f F => ?_⟩
  have sup : τ * α ⊔ τ * β = τ := funext fun z => by
    by_cases m : z ∈ A
    · simp [x.right (subset_around m), mul_le_of_le_one_right' (x.left_le z)]
    · simp [x.left m, mul_le_of_le_one_right' (x.right_le z)]
  obtain ⟨B, hi⟩ := d.exists_le (sup ▸ a.sup b)
  obtain ⟨k, u, U, v, V, w⟩ := exists_remainders d a b sup p F.1 (ε := 1 ⊓ ε / (B + 1)) (by positivity)
  have all {z} (y : z ∈ Y) : ‖u z - v z‖₊ ≤ ρ z ⊔ τ z := (congrArg _ (sub_add_cancel _ (f z))).ge.trans
    (add_le (le_sup_of_le_right ((w z y).trans (mul_le_of_le_one_left' inf_le_left))) (le_sup_of_le_left (F.2 z y)))
  obtain ⟨g, X, Z⟩ := G σ s k u (Sec_mono inter_subset_left (fun z m => by simp [← e m.1, x.right m.2]) U) v
    (Sec_mono sdiff_subset (fun z m => by simp [← e m.1, x.left m.2]) V) fun z m n => by simpa [← e m.1, x.left n, x.right m.2, l z m.2] using all m.1
  refine ⟨g - v, ⟨Z.1, fun z y => ?_⟩, -(g - u), neg_mem ⟨X.1, fun z y => ?_⟩, fun z y => (congrArg _ (by simp)).trans_le ((w z y).trans ?_)⟩
  · by_cases m : z ∈ A <;> dsimp only
    · rw [x.right (subset_around m), mul_one]
      exact (congrArg _ (sub_add_sub_cancel _ (u z) _)).ge.trans (add_le ((X.2 z ⟨y, m⟩).trans (by
        dsimp only; grw [← e y, Pi.mul_apply, Pi.mul_apply, x.left_le, x.right_le, mul_one, mul_one]))
        (le_mul_of_one_le_of_le o ((all y).trans (sup_le (l z (subset_around m)) le_rfl))))
    · simpa [← e y, x.left m] using Z.2 z ⟨y, m⟩
  · by_cases m : z ∈ A <;> dsimp only
    · grw [← le_sup_right]; simpa [← e y, x.right (subset_around m)] using X.2 z ⟨y, m⟩
    · rw [x.left m, mul_one]
      exact (congrArg _ (sub_sub_sub_cancel_right _ _ (v z))).ge.trans (Ideals.sub_le ((Z.2 z ⟨y, m⟩).trans (by
        dsimp only; grw [← e y, Pi.mul_apply, Pi.mul_apply, x.left_le, x.right_le, mul_one, mul_one, ← le_sup_right])) (le_mul_of_one_le_of_le o (all y)))
  · grw [inf_le_right, (hi z y).trans (le_self_add (b := 1)), div_mul_cancel₀ _ (by positivity)]

variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {H : Type} [TopologicalSpace H] [MeasureTheory.MeasureSpace H]
  [OpensMeasurableSpace H] {L : Cuts K P H}

theorem cutoff {s : L.Fun} {τ α β ρ : σ → P → ℝ≥0} (f : ∀ j, IsFn ⊥ (φ j)) (l : L.Le s fun i _ => ρ i) (w : IsWeight fun i (_ : H) => ρ i)
    (t : IsWeight fun i (_ : H) => τ i) (x : ∀ i, Parted A φ (α i) (β i)) (a : IsNef fun i (_ : H) z => τ i z * α i z)
    (b : IsNef fun i (_ : H) z => τ i z * β i z) (c : IsNef fun i (_ : H) z => τ i z * α i z * β i z) (p : ∀ i z, 0 < τ i z)
    (h : ∀ᶠ i in σ.𝒰, ∀ z ∈ around A φ, ρ i z ≤ τ i z) :
    ∃ F, (L.Le F fun i _ z => τ i z * β i z) ∧ L.Le (s - F) fun i _ z => (ρ i z ⊔ τ i z) * α i z := by
  have u : IsWeight fun i (_ : H) => α i := ⟨fun _ => .const _, fun _ _ => ⟨0, .of_forall fun i z _ => by simpa using (x i).left_le z⟩⟩
  obtain ⟨F, k, e⟩ := l.split (B := fun _ _ f => f) (τ := fun k i _ z => cond k (τ i z * β i z) ((ρ i z ⊔ τ i z) * α i z)) w
    (Bool.rec ((w.sup t).mul u) b.1) (fun _ => .id) (by
      filter_upwards [a.eventually_seq, b.eventually_seq, c.eventually_seq] with 𝕜 a b c R T ε q
      refine ⟨R, fun g _ => ?_⟩
      obtain ⟨𝓡, n, c⟩ := (c R g).out
      obtain ⟨C, G⟩ := exists_cutoff (A := A) (domain_region 𝕜 R) (fun j => (f j).mono bot_le) n
      filter_upwards [(a R g).nefOn, (b R g).nefOn, c, h, const_le_size C q] with i a b ⟨_, m, e⟩ h l f F
      obtain ⟨u, U, v, V, k⟩ := G _ m (τ := τ i) e (x i) a b (p i) h _ (size_pos T i) f F
      exact ⟨(cond · u v), Bool.rec (Sec_mono le_rfl (fun _ _ => mul_le_mul' l le_rfl) V) (Sec_mono le_rfl (fun _ _ => mul_le_mul' l le_rfl) U), by simpa using k⟩)
  exact ⟨_, k true, by simpa [← e] using k false⟩

end SteinbergForms.Lam.Wronskian
