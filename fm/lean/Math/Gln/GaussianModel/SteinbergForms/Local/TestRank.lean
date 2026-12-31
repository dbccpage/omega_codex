import Gln.GaussianModel.SteinbergForms.Local.TestModels

noncomputable section
namespace SteinbergForms.Local.Sections
open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Theta
open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {σ : Scale} {n : ℕ} {H Δ A S I α ι : Type} [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]}
  (𝒮 : Sections σ A toH mat) {k K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (T : Test k ι A) (Y : Fin T.m → K.Sub Unit) (g : ι → H) (U : ι → Tubes n)
  {C s ε : ℝ}

def Reaches (s : ℝ) : Prop := ∃ η ∈ Ioc (0 : ℝ) 1, ∀ C, ∀ᶠ θ in atTop, ∀ᶠ D in atTop, ∀ M : 𝒮.Model Unit T g, M.Good () U C D → s ≤ M.test () η Y θ

@[irreducible] def rank : ℝ := sSup {s | s ≤ 1 ∧ 𝒮.Reaches T Y g U s}

theorem reaches_zero : 𝒮.Reaches T Y g U 0 := ⟨1, by simp, fun _ => (eventually_ge_atTop 0).mono fun _ p => .of_forall fun _ _ _ => test_nonneg _ _ p⟩

variable {𝒮 T Y g U} in
theorem Reaches.le_rank (h : 𝒮.Reaches T Y g U s) (l : s ≤ 1) : s ≤ 𝒮.rank T Y g U := by rw [rank]; exact le_csSup ⟨1, fun _ h => h.1⟩ ⟨l, h⟩

theorem rank_mem : 𝒮.rank T Y g U ∈ Icc 0 1 :=
  ⟨(reaches_zero ..).le_rank zero_le_one, by rw [rank]; exact csSup_le ⟨0, zero_le_one, reaches_zero ..⟩ fun _ h => h.1⟩

variable (K) in
theorem test_le_rank (p : 0 < ε) : ∃ V ∈ 𝓝 (1 : H), ∀ C, ∀ᶠ θ in atTop, ∀ η ∈ Ioc (0 : ℝ) 1, ∀ D ≥ 8 * θ / η, ∀ {S g g' U U' y} {M : 𝒮.Model S T g'},
    (∀ l, 𝒮.Readable (U l) C) → M.Good y U' C D → (∀ l, Covers toH mat V C D (g l) (U l) (g' l) (U' l)) →
      ∀ Y : _ → K.Sub Unit, M.test y η Y θ ≤ 𝒮.rank T Y g U + ε := by
  obtain ⟨V, m, N⟩ := 𝒮.compare K T (half_pos p)
  refine ⟨V, m, fun C => ?_⟩
  filter_upwards [N C, eventually_gt_atTop 0] with θ h t η ⟨a, b⟩ D d S g g' U U' y M r G cov Y
  refine sub_le_iff_le_add.1 (Reaches.le_rank ⟨η / 4, ⟨by positivity, by linarith⟩, fun C' => ?_⟩ (by linarith [show M.test y η Y θ ≤ 1 from test_le_one _ _ t]))
  filter_upwards [N (max (max C C') 0), eventually_ge_atTop θ] with θ' h' l
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop (4 * θ' / (η / 2 - η / 4))] with E e f P F
  obtain ⟨Q, q⟩ := 𝒮.exists_model T r g E
  have u := h (η := η / 2) (by linarith) (by linarith) b (le_of_eq_of_le (by rw [sub_half]; field_simp; norm_num) d) (q.mono le_rfl e) G cov Y
  have v := h' (by linarith) (by linarith) (by linarith) f (F.mono (by simp) le_rfl) (q.mono (by simp) le_rfl) (fun l => (Shift.refl (r l).anti (by simp)).covers m) Y
  linarith [show Q.test () (η / 2) Y θ ≤ Q.test () (η / 2) Y θ' from test_mono _ _ t l]

variable {𝒮 T Y g U}

theorem le_test (r : ∀ l, 𝒮.Readable (U l) C) (h : s < 𝒮.rank T Y g U) : ∃ e > 0, ∀ C, ∃ B, ∀ η ∈ Icc (-1 : ℝ) e, ∀ θ ≥ B, ∀ {S U' y} {M : 𝒮.Model S T g},
    M.Good y U' C B → (∀ l, Shift C B (U l) (U' l)) → s ≤ M.test y η Y θ := by
  rw [rank] at h
  obtain ⟨t, ⟨-, e, ⟨a, b⟩, R⟩, l⟩ := exists_lt_of_lt_csSup (by exact ⟨0, zero_le_one, reaches_zero ..⟩) h
  obtain ⟨V, m, N⟩ := 𝒮.compare K T (sub_pos.2 l)
  refine ⟨_, half_pos a, fun C' => ?_⟩
  obtain ⟨θ, N, R, p⟩ := ((N (max C C')).and ((R (max C C')).and (eventually_gt_atTop 0))).exists
  obtain ⟨B, R, o, q⟩ := (R.and ((eventually_ge_atTop θ).and (eventually_ge_atTop (4 * θ / (e - e / 2))))).exists
  obtain ⟨Q, G⟩ := 𝒮.exists_model T (fun l => (r l).mono (le_max_left C C')) g B
  refine ⟨B, fun η ⟨i, j⟩ θ' k S U' y M F sh => le_trans ?_ (test_mono _ _ p (o.trans k))⟩
  have := N i (by linarith) b (le_trans (by gcongr; linarith) q) (F.mono (by simp) le_rfl) G
    (fun l => Shift.covers (fun s i => ((r l).anti (by simp)).trans (sh l s i)) m) Y
  change s ≤ M.test y η Y θ; linarith [R Q G]

theorem eventually_lt_rank {F : Filter I} {g' : I → ι → H} {U' : I → ι → Tubes n} (r : ∀ l, 𝒮.Readable (U l) C) (r' : ∀ᶠ i in F, ∀ l, 𝒮.Readable (U' i l) C)
    (c : ∀ V ∈ 𝓝 1, ∀ D, ∀ᶠ i in F, ∀ l, Covers toH mat V C D (g' i l) (U' i l) (g l) (U l)) (p : 0 ≤ C) (h : s < 𝒮.rank T Y g U) :
    ∀ᶠ i in F, s < 𝒮.rank T Y (g' i) (U' i) := by
  obtain ⟨t, l, h⟩ := exists_between h
  obtain ⟨e, q, L⟩ := le_test r h
  obtain ⟨⟨B, L⟩, V, m, N⟩ := And.intro (L C) (𝒮.test_le_rank K T (half_pos (sub_pos.2 l)))
  obtain ⟨θ, N, o⟩ := ((N C).and (eventually_ge_atTop B)).exists
  obtain ⟨M, G⟩ := 𝒮.exists_model T r g (max B (8 * θ / min e 1))
  have z := lt_min q one_pos
  filter_upwards [r', c V m _] with i r' c
  linarith [N (min e 1) ⟨z, by simp⟩ _ (le_max_right ..) r' G c Y, L (min e 1) ⟨by linarith, by simp⟩ θ o (G.mono le_rfl (by simp)) fun l => .refl (r l).anti p]

theorem rank_le_rank {g' U'} (h : ∀ᶠ C in atTop, ∀ l, 𝒮.Readable (U l) C ∧ 𝒮.Readable (U' l) C ∧
    ∃ δ, g l = toH δ * g' l ∧ ∀ s ≥ 0, U l (s + C) ⊆ act (mat δ).1 '' U' l s) : 𝒮.rank T Y g U ≤ 𝒮.rank T Y g' U' := by
  obtain ⟨C, h, p⟩ := (h.and (eventually_ge_atTop 0)).exists
  exact le_of_forall_lt fun s => eventually_lt_rank (F := pure ()) (g' := fun _ => g') (U' := fun _ => U') (h · |>.1) (fun l => (h l).2.1)
    (fun V m D l => (h l).2.2.imp fun δ ⟨e, k⟩ => ⟨⟨1, mem_of_mem_nhds m, by simpa⟩, fun s i => k s i.1⟩) p

variable (T Y g) in
theorem exists_models {Z : Set S} {u : α → S → Cl} {U : S → ι → Tubes n} (r : ∀ l, 𝒮.ReadableOn Z u (U · l) C) (p : 0 ≤ C) :
    ∃ (M : ℕ → 𝒮.Model S T g) (η : ℕ → ℝ), (∀ m : ℕ, ∃ D ≥ (m + 1 : ℝ), ∀ b, (M m b).Slow Z u D) ∧
      (∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ y ∈ Z, (M m).test y (η m) Y (m + 1) ≤ 𝒮.rank T Y g (U y) + ε) ∧
      ∀ y ∈ Z, ∀ δ > 0, ∀ s < 𝒮.rank T Y g (U y), ∀ᶠ m : ℕ in atTop, s ≤ (M m).test y (η m) Y (δ * (m + 1)) := by
  choose M sl G using fun (m : ℕ) b => r (T.label b) (g (T.label b)) (T.degree b) (8 * (m + 1) / (m + 1 : ℝ)⁻¹)
  have t : Tendsto (fun m : ℕ => (m + 1 : ℝ)) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have le (m : ℕ) : (m + 1 : ℝ) ≤ 8 * (m + 1) / (m + 1 : ℝ)⁻¹ := by rw [div_inv_eq_mul]; nlinarith [m.cast_nonneg (α := ℝ)]
  refine ⟨M, fun m => (m + 1)⁻¹, fun m => ⟨_, le m, sl m⟩, fun ε e => ?_, fun y i δ d s l => ?_⟩
  · obtain ⟨V, v, N⟩ := 𝒮.test_le_rank K T e
    filter_upwards [t.eventually (N C)] with m N y i
    exact N _ ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩ _ le_rfl (U' := U y) (fun l => (r l).readable i) (G m · y i)
      (fun l => (Shift.refl ((r l).readable i).anti p).covers v) Y
  obtain ⟨e, q, L⟩ := le_test (fun l => (r l).readable i) l
  obtain ⟨B, L⟩ := L C
  filter_upwards [t.eventually_ge_atTop B, (t.const_mul_atTop d).eventually_ge_atTop B, t.inv_tendsto_atTop.eventually_le_const q] with m a b c
  exact L _ ⟨neg_one_lt_zero.le.trans (inv_pos.2 m.cast_add_one_pos).le, c⟩ _ b (U' := U y) (fun b => (G m b y i).mono le_rfl (a.trans (le m))) fun l => .refl ((r l).readable i).anti p

end SteinbergForms.Local.Sections
