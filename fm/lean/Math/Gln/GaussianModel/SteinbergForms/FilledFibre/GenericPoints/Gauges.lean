import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericPoints.ThetaPlurisubharmonicity

noncomputable section
namespace SteinbergForms.Filling.Typical.Factors
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Local Theta Chow
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Shtuka)
open Cells (apart)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {k K : Lin} [Tensor k] [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {G H Δ A ι : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]} [Finite ι]
  (F : Factors n G H ι) (𝒮 : Sections σ A toH mat) (T : Test k ι A) (Y : Fin T.m → K.Sub Unit) (Γ : Subgroup (G × SL(n, ℚ_[ℓ]))) (S : Set (G × Shtuka Cl n)) (E D θ τ : ℝ)

theorem same_covers {N U g} (h : N ∈ 𝓝 (1 : H)) {C E D : ℝ} (r : 𝒮.Readable U C) (p : 0 ≤ E) : Sections.Covers toH mat N E D g U g U :=
  Shift.covers (fun _ _ => r.anti (by linarith)) h

theorem margins_mono {S : Type} {κ μ : σ → Type} [∀ i, Fintype (κ i)] {𝒜 𝓤} {θ D : ℝ} {a : S → ∀ i, Matrix (μ i) (κ i) Cl} (h : Margins 𝒜 𝓤 D a) (l : θ ≤ D) :
    Margins 𝒜 𝓤 θ a :=
  ⟨h.int, h.mem, fun ε e => (h.slow ε e).imp fun _ => .imp_right (·.mono fun i => .imp fun _ => .imp_right fun h p m v s k =>
    h p m v s (k.trans (Lengths.small_le_small (by linarith) i)))⟩

def values (x : G × Shtuka Cl n) : Set ℝ := insert 0 {t | ∃ y ∈ S, (∃ γ ∈ Γ, (γ.1 * x.1, γ.2 • x.2) = y) ∧ ∃ η ≤ τ,
  ∃ (P : Type) (M : 𝒮.Model P T (F.leaves y.1)) (p : P), M.Good p (F.tubes y.2) E D ∧ M.test p η Y θ + (η / τ - 1) = t}

variable {F 𝒮 T Y Γ S E D θ τ}

theorem values_le (p : 0 < θ) (o : 0 < τ) (x) : 1 ∈ upperBounds (F.values 𝒮 T Y Γ S E D θ τ x) := by
  rintro _ (rfl | ⟨y, -, -, η, l, P, M, z, -, rfl⟩); · exact zero_le_one
  linarith [show M.test z η Y θ ≤ 1 from test_le_one _ _ p, (div_le_one o).2 l]

theorem values_smul {γ} (m : γ ∈ Γ) (g z) : F.values 𝒮 T Y Γ S E D θ τ (γ.1 * g, γ.2 • z) = F.values 𝒮 T Y Γ S E D θ τ (g, z) := by
  have k (y) : (∃ δ ∈ Γ, (δ.1 * (γ.1 * g), δ.2 • γ.2 • z) = y) ↔ ∃ δ ∈ Γ, (δ.1 * g, δ.2 • z) = y :=
    (Equiv.mulRight γ).exists_congr fun _ => by simp [mul_mem_cancel_right m, mul_assoc, mul_smul]
  simp only [values, k]

variable (F 𝒮 T Y) in
theorem exists_gauges (fin : ∀ {C}, IsCompact C → ((Γ : Set (G × SL(n, ℚ_[ℓ]))) ∩ C).Finite) (rat : ∀ γ ∈ Γ, ∃ δ, toH δ = F.map γ.1 ∧ (mat δ).1 = γ.2) {C B}
    (c : IsCompact C) (b : Leaf.Bounded B) : ∃ 𝒜 ∈ Leaf.Potential.fine B, ∀ ε > 0, ∃ f : ℕ → _, (∀ j, Gauge Γ 𝒜 C B ε (f j)) ∧
      ∀ {I : Type} {𝒰 : Ultrafilter I} {V : ValuedPow 𝒰 1 K} {x : I → G × Shtuka Cl n} {X}, (∀ᶠ i in 𝒰, x i ∈ C ×ˢ B) →
        (∀ l, 𝒮.Converges V (fun i => F.leaves (x i).1 l) (fun i => F.tubes (x i).2 l) (X l)) →
          (∀ j, ∀ᶠ i in 𝒰, f j (x i) ≤ 1 - (T.config X).count (fun a => V.diag one_pos (Y a)) + ε) ∧
          ∀ η ∈ Ioc 0 1, ∀ᶠ j in atTop, ∀ᶠ i in 𝒰, 1 - (T.config (lower η X)).count (fun a => V.diag one_pos (Y a)) - ε ≤ f j (x i) := by
  choose 𝒜 fine slow using fun l => exists_good_margins 𝒮 b (F.matrix l) (F.pos l)
  obtain ⟨E, E0, cover, slow, readable⟩ := ((eventually_ge_atTop 0).and <| (F.eventually_covers fin rat c b).and <| (eventually_all.2 slow).and <|
    eventually_all.2 fun l => 𝒮.readable_tame ((tame_of_bounded b).translate (F.matrix l).det_ne_zero) (F.pos l)).exists
  replace readable {x : G × Shtuka Cl n} (m : x ∈ C ×ˢ B) (l) : 𝒮.Readable (F.tubes x.2 l) E := readable l _ ⟨_, m.2, rfl⟩
  have read {x : G × Shtuka Cl n} (m : x ∈ C ×ˢ B) (D) := 𝒮.exists_model T (readable m) (F.leaves x.1) D
  refine ⟨_, iInter_mem.2 fine, fun δ _ => ?_⟩
  obtain ⟨ε, e, rfl⟩ : ∃ ε > 0, 5 * ε = δ := ⟨δ / 5, by positivity, by ring⟩
  obtain ⟨N, nN, cmp⟩ := Sections.compare 𝒮 K T e
  choose θ hθ big using fun j : ℕ => ((cmp E).and (eventually_gt_atTop (j : ℝ))).exists
  have θ0 (j) := (big j).trans_le' j.cast_nonneg
  obtain ⟨τ, -, τ0, lim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  let D (j) := max (θ j) (4 * θ j / (ε * τ j))
  let f (j x) := sSup (F.values 𝒮 T Y Γ (C ×ˢ B) E (D j) (θ j) (τ j) x)
  have le (j) {x t} (m : t ∈ F.values 𝒮 T Y Γ (C ×ˢ B) E (D j) (θ j) (τ j) x) : t ≤ f j x := le_csSup ⟨1, values_le (θ0 j) (τ0 j).1 x⟩ m
  choose U u r r0 cover using fun j => cover N nN (D j)
  have key (j) {x} (m : x ∈ C ×ˢ B) : f j x ≤ 3 * ε ∨ ∃ η ∈ Icc (ε * τ j) (τ j), ∀ y ∈ C ×ˢ B, x.1⁻¹ * y.1 ∈ U j ∧ apart x.2 y.2 ≤ r j →
      ∀ {P p} {M : 𝒮.Model P T (F.leaves y.1)}, M.Good p (F.tubes y.2) E (D j) → f j x ≤ M.test p η Y (θ j) + (η / τ j - 1) + 3 * ε := by
    obtain ⟨_, rfl | ⟨_, i, ⟨γ, g, rfl⟩, η, l, P, M, z, good, rfl⟩, top⟩ := exists_lt_of_lt_csSup (insert_nonempty ..) (sub_lt_self (f j x) e)
    · left; linarith
    obtain ⟨p, o⟩ := τ0 j
    refine (le_or_gt η (2 * ε * τ j)).imp (fun s => by linarith [show M.test z η Y (θ j) ≤ 1 from test_le_one _ _ (θ0 j), (div_le_iff₀ p).2 s]) fun s => ?_
    have q := mul_pos e p
    refine ⟨η - ε * τ j, ⟨by linarith, by linarith⟩, fun y k a _ _ M' h => ?_⟩
    rw [sub_div, mul_div_cancel_right₀ _ p.ne']
    linarith [hθ j (η := η - ε * τ j) (η' := η) (by linarith) (by linarith) (by linarith) (by simp [D]) h good (cover j x m y k a.1 a.2 γ g i) Y]
  have self (j) (x : G × Shtuka Cl n) : x.1⁻¹ * x.1 ∈ U j ∧ apart x.2 x.2 ≤ r j := by simp [mem_of_mem_nhds (u j), (r0 j).le]
  refine ⟨f, fun j => ⟨fun x => ⟨le j (.inl rfl), csSup_le (insert_nonempty ..) (values_le (θ0 j) (τ0 j).1 x)⟩, fun _ m g z => congrArg sSup (values_smul m g z),
    ⟨_, u j, _, r0 j, fun x m y i a d => ?_⟩, fun V chart sub g m z i => ?_⟩, fun {I 𝒰 V x X} mem conv => ?_⟩
  · obtain l | ⟨η, k, l⟩ := key j m; · linarith [le j (x := y) (.inl rfl)]
    obtain ⟨M, h⟩ := read i (D j)
    linarith [l y i ⟨a, d⟩ h, le j (x := y) (.inr ⟨y, i, ⟨1, one_mem _, by simp⟩, η, k.2, _, M, _, h, rfl⟩)]
  · obtain l | ⟨η, k, l⟩ := key j (x := (g, z)) ⟨m, sub i⟩; · exact ⟨fun _ => 0, (IsWeight.const 0).1, by dsimp only; linarith, fun _ _ => le j (.inl rfl)⟩
    choose M good margins using fun a => slow (T.label a) V (mem_iInter.1 chart _) sub (F.leaves g (T.label a)) (T.degree a) (D j)
    refine ⟨fun z => Sections.Model.test (g := F.leaves g) M z η Y (θ j) + (η / τ j - 1), .add (subnorm_test (fun a => margins_onFactor
      (margins_mono (margins _ _) le_sup_left)) Y (θ0 j).le) (IsWeight.const _).1, ?_,
      fun y i => le j (.inr ⟨(g, y), ⟨m, sub i⟩, ⟨1, one_mem _, by simp⟩, η, k.2, _, M, y, (good · y i), rfl⟩)⟩
    exact (l (g, z) ⟨m, sub i⟩ (self j _) (M := M) (good · z i)).trans (by dsimp only; linarith)
  obtain ⟨M, good, count⟩ := Sections.exists_count T conv
  obtain ⟨E', good, lE⟩ := (good.and (eventually_ge_atTop E)).exists
  replace count (η) : 1 - (T.config (lower η X)).count (fun a => V.diag one_pos (Y a)) = _ := count η fun _ => Y
  refine ⟨fun j => ?_, fun η o => ?_⟩
  · obtain ⟨Θ, cmp, l⟩ := ((cmp E').and (eventually_ge_atTop (θ j))).exists
    have top := limTest_le_iff.1 (count 0).ge Θ ((θ0 j).trans_le l) _ (lt_add_of_pos_right _ e); rw [lower_zero] at top
    filter_upwards [mem, top, good (max (D j) (4 * Θ / (ε * τ j)))] with i m (top : (M i).test () 0 Y Θ ≤ _) good
    obtain k | ⟨η, o, k⟩ := key j m; · linarith [show 0 ≤ (M i).test () 0 Y Θ from test_nonneg _ _ ((θ0 j).le.trans l)]
    obtain ⟨⟨M', h⟩, q⟩ := And.intro (read m (max (D j) (4 * Θ / (ε * τ j)))) (mul_pos e (τ0 j).1)
    linarith [k _ m (self j _) (h.mono le_rfl le_sup_left), show M'.test () η Y (θ j) ≤ M'.test () η Y Θ from test_mono _ _ (θ0 j) l, (div_le_one (τ0 j).1).2 o.2,
      cmp (η := 0) (by simp) (q.trans_le o.1) (o.2.trans (τ0 j).2.le) (le_sup_of_le_right (div_le_div_of_nonneg_left (by linarith [θ0 j]) q (by simpa using o.1))) good
        (h.mono lE le_rfl) (fun l => same_covers 𝒮 nN (readable m l) (E0.trans lE)) Y]
  obtain ⟨Θ, p, low⟩ := le_limTest_iff.1 (count η).le _ (sub_lt_self _ e)
  filter_upwards [(tendsto_atTop_mono (big · |>.le) tendsto_natCast_atTop_atTop).eventually ((cmp E').and (eventually_ge_atTop Θ)), lim.eventually_lt_const o.1] with j ⟨cmp, l⟩ lt
  filter_upwards [mem, low, good (max (D j) (4 * θ j / (η - τ j)))] with i m (low : _ ≤ (M i).test () η Y Θ) good
  obtain ⟨M', h⟩ := read m (max (D j) (4 * θ j / (η - τ j)))
  linarith [le j (x := x i) (.inr ⟨_, m, ⟨1, one_mem _, by simp⟩, _, le_rfl, _, M', _, h.mono le_rfl le_sup_left, rfl⟩), div_self (τ0 j).1.ne',
    show (M i).test () η Y Θ ≤ (M i).test () η Y (θ j) from test_mono _ _ p l,
    cmp (by linarith [(τ0 j).1]) lt o.2 le_sup_right (h.mono lE le_rfl) good (fun l => same_covers 𝒮 nN (readable m l) (E0.trans lE)) Y]

end SteinbergForms.Filling.Typical.Factors
