import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.ApproximateCodes.SurfaceCodes
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.ApproximateCodes.BellMean
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Average
open Function Finset Filter Topology
open LinearMap (funLeft ker)
open scoped UpperHalfPlane BigOperators
variable {R ι : Type} [Ring R] [Algebra ℂ R] [HasDim R] [Fintype ι] [DecidableEq ι] {τ : Bool → ℍ} {e : Bool ↪ ι}

theorem exists_weights : ∀ n, ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (κ : B → ℕ),
    ∀ F : B → ℝ, (∀ b, 0 ≤ F b) → ∀ j < n, ∃ b, κ b = j ∧ F b ≤ 2 ^ (j + 1) * 𝔼 b, F b
  | 0 => ⟨Unit, inferInstance, inferInstance, 0, by simp⟩
  | n + 1 => by
    obtain ⟨B, _, _, κ, h⟩ := exists_weights n
    refine ⟨Bool × B, inferInstance, inferInstance, fun p => cond p.1 0 (κ p.2 + 1), fun F p j l => ?_⟩
    have k f : 𝔼 b, F (f, b) ≤ 2 * 𝔼 b, F b := by
      rw [← univ_product_univ, expect_product]
      exact (single_le_sum (fun f _ => expect_nonneg fun b _ => p (f, b)) (mem_univ f)).trans (Fintype.card_mul_expect _).ge
    obtain _ | j := j
    · obtain ⟨b, -, l⟩ := exists_le_of_expect_le univ_nonempty (k true)
      exact ⟨(true, b), rfl, by simpa using l⟩
    · obtain ⟨b, rfl, l⟩ := h _ (fun b => p (false, b)) j (by omega)
      exact ⟨(false, b), rfl, by grw [l, k, ← mul_assoc, ← pow_succ]⟩

theorem eventually_contains {α : Type} (a : α) : ∀ᶠ s : Finset α in atTop, a ∈ s := (eventually_ge_atTop {a}).mono fun _ h => h (mem_singleton_self a)

structure Meets (a : Near R ι τ) (e : Bool ↪ ι) (T : Test τ) (U : Bool → ℕ → ℂ) (Y : Finset ℂ) (𝒮 : Finset (ι → ℤ)) (𝒬 : Finset (Pair ι)) (n : ℕ)
    (C δ ε g : ℝ) : Prop where
  gap : g ≤ ε
  line {f s} (c) {d : ℕ} {α : Type} [Finite α] {y : α → ℂ} {k : Fin d → α} : s ∈ 𝒮 → (∀ j, y j ∈ Y) → Apart (τ f) (y ∘ k) →
    realDim (a.F.code a.M f s d c y ⊓ ker (funLeft R a.M k)) ≤ (Nat.card α * g + ε) * realDim a.M ∧
      excess ⊤ ((a.F.code a.M f s d c y).map (funLeft R a.M k)) ≤ (Nat.card (Fin d) * g + ε) * realDim a.M
  plane {q} {α : Type} {y : α → ℂ} {k : Fin 1 → α} : q ∈ 𝒬 → (∀ j, y j ∈ Y) → y ∘ k = 0 →
    a.F.deficit a.M q y k k ≤ (Nat.card (Fin 1 × Fin 1) * g + ε) * realDim a.M
  height {j} {α : Type} {y : α → ℂ} {k l : Fin (2 ^ j) → α} : j < n → (∀ j, y j ∈ Y) → y ∘ k = U true ∘ Fin.val → y ∘ l = U false ∘ Fin.val →
    a.F.deficit a.M ⟨true, false, Pi.single (e true) 1, Pi.single (e true) 1⟩ y k l ≤ (Nat.card (Fin (2 ^ j) × Fin (2 ^ j)) * g + 2 ^ (j + 1) * C) * realDim a.M
  bell : a.F.value a.M T e ≤ (Nat.card (Bool × Bool → Fin T.side) * g + (T.bound - δ)) * realDim a.M

theorem exists_meets (h : HasNearlyFlatSheaves R τ (fun V _ _ => EmbedsInFiniteFree R V) e) {U : Bool → ℕ → ℂ} (apart : ∀ f, Apart (τ f) (U f)) :
    ∃ (𝒯 : Finset (Test τ)) (C : ℝ), ∃ δ > 0, ∀ Y 𝒮 (𝒬 : Finset (Pair ι)) n, 0 ∉ 𝒮 → (∀ q ∈ 𝒬, Compatible q.f q.s q.f' q.t) → ∀ ε > 0,
      ∃ (a : Near R ι τ) (T : 𝒯) (g : ℝ), Meets a e T U Y 𝒮 𝒬 n C δ ε g := by
  obtain ⟨𝒯, C, δ, p, h⟩ := h
  refine ⟨𝒯, C, δ, p, fun Y₀ 𝒮 𝒬 n nz com ε p => ?_⟩
  obtain ⟨B, _, _, κ, weights⟩ := exists_weights n
  obtain ⟨Y, old, zero, new⟩ : ∃ Y : Finset ℂ, (∀ y ∈ Y₀, y ∈ Y) ∧ 0 ∈ Y ∧ ∀ b (j : Fin (2 ^ κ b)), U true j ∈ Y ∧ U false j ∈ Y :=
    Eventually.exists (f := atTop) (by simp only [eventually_and, eventually_all, eventually_all_finset, eventually_contains, implies_true, and_self])
  obtain ⟨O, o₁, o₂, o₃⟩ : ∃ O : Finset (Bool → ι → ℂ), (∀ f, ∀ s ∈ 𝒮, ∀ y ∈ Y₀, along f s y ∈ O) ∧
      (∀ y ∈ Y₀, ∀ z ∈ Y₀, (∀ q ∈ 𝒬, along q.f q.s y + along q.f' q.t z ∈ O) ∧ along true (Pi.single (e true) 1) y + along false (Pi.single (e true) 1) z ∈ O) ∧
        ∀ T ∈ 𝒯, ∀ p : Bool × Bool → Fin T.side, ∑ q, along q.1 (Pi.single (e q.2) 1) (T.grid q.1 (p q)) ∈ O :=
    Eventually.exists (f := atTop) (by simp only [eventually_and, eventually_all, eventually_all_finset, eventually_contains, implies_true, and_self])
  obtain ⟨Z, z₁, z₂, z₃, z₄, z₅⟩ : ∃ Z : Finset ℂ, 1 ∈ Z ∧ (∀ f, (τ f : ℂ) ∈ Z) ∧ (∀ y ∈ Y, y ∈ Z) ∧ (∀ o ∈ O, ∀ f i, o f i ∈ Z) ∧ ∀ T ∈ 𝒯, ∀ f j, T.grid f j ∈ Z :=
    Eventually.exists (f := atTop) (by simp only [eventually_and, eventually_all, eventually_all_finset, eventually_contains, implies_true, and_self])
  obtain ⟨m, large, small, free⟩ : ∃ m, 8 * #Y ≤ m ∧ (∀ s ∈ 𝒮, ∀ i, (s i).natAbs ≤ m) ∧ ∀ q ∈ 𝒬, ∀ ν [NeZero ν], ν.Prime → m < ν → Free τ ν q := by
    refine Eventually.exists <| (eventually_ge_atTop _).and <| (𝒮.eventually_all.2 fun _ _ => eventually_all.2 fun _ => eventually_ge_atTop _).and <|
      𝒬.eventually_all.2 fun q k => ?_
    obtain ⟨m, h⟩ := exists_free τ (com q k)
    exact (eventually_ge_atTop m).mono fun _ l ν _ p k => h ν p (l.trans_lt k)
  obtain ⟨ν, lt, prime, h⟩ := h 𝒮 𝒬 m nz com ε p
  have : NeZero ν := ⟨prime.ne_zero⟩
  let P := Submodule.span ℚ (Set.range fun z : Z => z.1)
  have mem {z} (k : z ∈ Z) : z ∈ P := Submodule.subset_span ⟨⟨z, k⟩, rfl⟩
  have per f q : period (τ f) q ∈ P := by simpa [period_apply] using add_mem (zsmul_mem (mem z₁) q.1) (zsmul_mem (mem (z₂ f)) q.2)
  obtain ⟨w, gap, holds⟩ := exists_window (ν := ν) per (fun o k f i => mem (z₄ o k f i)) p
  have one f : Apart (τ f) (0 : Fin 1 → ℂ) := Subsingleton.pairwise
  let high (x : w.A) (b : B) := plane ν Y ((apart true).comp Fin.val_injective) ((apart false).comp Fin.val_injective) (new b) x.1.lift
  have lies (x : w.A) := w.lies (w.subset x.2)
  have fits x b : (high x b).Fits P (m * ν ^ 2) := plane_fits (lies x) per (fun y k => mem (z₃ y k)) large
  obtain ⟨V, _, _, _, _, W, r, pos, T, test, (_ : EmbedsInFiniteFree R V), rank, flat, planes, height, bell⟩ := h P (Set.countable_coe_iff.1 (inferInstanceAs (Countable P))) per
    (fun T k f j => mem (z₅ T k f j)) (B × w.A) (fun a q => plane ν Y (one _) (one _) (fun _ => ⟨zero, zero⟩) a.2.1.lift) (fun a => high a.2 a.1)
    (·.2.1.lift) (fun a _ => plane_fits (lies a.2) per (fun y k => mem (z₃ y k)) large) (fun _ => fits ..) (lies ·.2)
  simp only [← univ_product_univ, expect_product, Fintype.expect_const] at planes height bell
  replace rank : Even W P r := fun x k => by rw [realDim, rank.eq k, ENNReal.toReal_ofReal pos.le]
  refine ⟨{ N := _, F := mean ν W, M := vectors W w.Φ, pos := ?_ }, ⟨T, test⟩, _, gap, ?_, ?_, ?_, w.value_le rank (fun _ => holds _ (o₃ T test _)) bell⟩
  · rw [realDim_vectors fun _ k => rank _ (w.lies k)]
    exact mul_pos (mod_cast (w.nonempty.mono w.subset).card_pos) pos
  · intro f s c d α _ y k hs hy a
    obtain ⟨i, z⟩ := ne_iff.1 (ne_of_mem_of_not_mem hs nz)
    have cop := coprime_of_lt prime z ((small s hs i).trans_lt lt)
    have u j := mem (z₃ _ (old _ (hy j)))
    have v j := holds _ (o₁ f s hs _ (hy j))
    exact ⟨w.kernel_le rank c cop (flat f s hs) a (per f) u v (by positivity), w.image_le rank c cop (flat f s hs) a (per f) u v⟩
  · intro q α y k hq hy z
    exact w.deficit_le rank (free q hq ν prime lt) z z (fun j => old _ (hy j)) (fun i j => holds _ ((o₂ _ (hy i) _ (hy j)).1 q hq)) (planes ⟨q, hq⟩)
  · intro j α y k l hj hy u v
    obtain ⟨b, rfl, le⟩ := weights _ (fun b => expect_nonneg (s := univ) fun x _ => sub_nonneg.2 <|
      count_le (s := Pi.single (e true) 1) (t := Pi.single (e true) 1) rank (fits x b)) j hj
    have cop : IsCoprime (ν : ℤ) ((Pi.single (e true) 1 : ι → ℤ) (e true)) := by simp [isCoprime_one_right]
    exact w.deficit_le rank (free_mixed (by simp) cop cop) u v (fun j => old _ (hy j)) (fun i j => holds _ (o₂ _ (hy i) _ (hy j)).2)
      (le.trans ((mul_le_mul_of_nonneg_left height (by positivity)).trans_eq (mul_left_comm ..)))

theorem exists_converges (h : HasNearlyFlatSheaves R τ (fun V _ _ => EmbedsInFiniteFree R V) e) :
    ∃ (I : Type) (𝒰 : Ultrafilter I) (N : I → ℕ) (a : I → Near R ι τ), Tendsto N 𝒰 atTop ∧ Converges (𝒰 : Filter I) a e := by
  classical
  choose U apart _ using fun f => exists_apart (τ f) ℕ Set.countable_empty
  obtain ⟨𝒯, C, δ, p, h⟩ := exists_meets h apart
  let I := Finset ℂ × Finset (ι → ℤ) × Finset (Pair ι) × ℕ
  choose a T g h using fun i : I => h i.1 (i.2.1.erase 0) {q ∈ i.2.2.1 | Compatible q.f q.s q.f' q.t} i.2.2.2 (by simp) (by simp)
    (1 / (i.2.2.2 + 1)) (by positivity)
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (α := I) (atTop ×ˢ atTop ×ˢ atTop ×ˢ atTop : Filter I)
  replace le := tendsto_id'.2 le
  have points {α : Type} [Finite α] (y : α → ℂ) : ∀ᶠ i : I in 𝒰, ∀ j, y j ∈ i.1 := eventually_all.2 fun _ => le.fst (eventually_contains _)
  have zero : Tendsto (fun i : I => (1 / (i.2.2.2 + 1) : ℝ)) 𝒰 (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp le.snd.snd.snd
  have key {N : ℕ} {x u : I → ℝ} {b c} (t : Tendsto u 𝒰 (𝓝 b)) (l : b < c) (k : ∀ᶠ i in 𝒰, x i ≤ (N * g i + u i) * realDim (a i).M) :
      ∀ᶠ i in 𝒰, x i ≤ c * realDim (a i).M := by
    filter_upwards [k, ((zero.const_mul (N : ℝ)).add t).eventually_lt_const (u := c) (by simpa)] with i k l
    grw [k, (h i).gap, l] <;> simp
  refine ⟨I, 𝒰, _, a, le.snd.snd.snd, fun f s c d α _ y k n ap ε p => ?_, fun q α _ y k c z ε p => ?_, fun ε p => ?_, ?_⟩
  · have := ((points y).and (le.snd.fst (eventually_contains s))).mono fun i m => (h i).line c (mem_erase.2 ⟨n, m.2⟩) m.1 ap
    exact (key zero p (eventually_and.1 this).1).and (key zero p (eventually_and.1 this).2)
  · exact key zero p <| ((points y).and (le.snd.snd.fst (eventually_contains q))).mono fun i m => (h i).plane (mem_filter.2 ⟨m.2, c⟩) m.1 z
  · obtain ⟨j, l⟩ := pow_unbounded_of_one_lt (2 * C / ε) one_lt_two
    refine ⟨2 ^ j, by positivity, _, fun f => (apart f).comp Fin.val_injective, fun α _ y k k' u v => key tendsto_const_nhds ?_ <|
      ((points y).and (le.snd.snd.snd (eventually_gt_atTop j))).mono fun i m => (h i).height m.2 m.1 u v⟩
    have := mul_lt_mul_of_pos_left ((div_lt_iff₀ p).1 l) (pow_pos two_pos j)
    push_cast; rw [pow_succ]; linarith
  · obtain ⟨t, k⟩ := (𝒰.eventually_exists_iff (P := fun t i => T i = t)).1 (by simp)
    exact ⟨t, t.1.bound - δ / 2, by linarith, key (tendsto_const_nhds (x := t.1.bound - δ)) (by linarith) (k.mono fun i e => e ▸ (h i).bell)⟩
