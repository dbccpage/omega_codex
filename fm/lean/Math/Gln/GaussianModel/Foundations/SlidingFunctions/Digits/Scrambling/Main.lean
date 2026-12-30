import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Scrambling.Bessel
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Gates

noncomputable section
namespace GaussianFoundations.SlidingFunctions.BesselInequality
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Function Real
variable {L : Lin} [World L] {ℓ s n N : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (c : Lead R) {ι : Type} [Fintype ι] {C ε η : ℝ} {Λ : L.SubspaceFlag → ℝ}
  {b : Fin s → ℤ_[ℓ]} {δ : Controls ℓ → UnitAddCircle} {S : Set ℕ}

theorem Scrambles.controls (h : Scrambles N ε δ) : Scrambles N ε fun x : State ℓ => δ (x ∘ .inr) :=
  ⟨h.1.controls, h.2.imp fun _ => .imp fun _ ⟨a, b, u⟩ => ⟨a, b, u.1.controls, fun A => (unif_controls (u.1.map (· ∈ A))).trans_le (u.2 A)⟩⟩

theorem coefficient_apart (S : Set ℕ) : DependsOn (coefficient 0 n b) (.inr '' S)ᶜ :=
  (dependsOn_coefficient 0 n b).mono (by rintro _ m ⟨_, _, rfl⟩; simp at m)

theorem shifted_apart (d : DependsOn δ Sᶜ) : DependsOn (fun x => coefficient 0 n b x + δ (x ∘ .inr)) (.inr '' S)ᶜ :=
  fun _ _ e => congrArg₂ _ (coefficient_apart S e) (d fun i m => e _ (by simpa))

theorem isVariable_shifted (v : IsVariable N (coefficient 0 n b)) (f : Finitary δ) : IsVariable N fun x => coefficient 0 n b x + δ (x ∘ .inr) :=
  ((v.apart (.const _) (fun _ _ _ => rfl) (coefficient_apart univ) (k' := fun x => δ (x ∘ .inr)) (by simpa using dependsOn_inr δ)).add f.controls
    fun _ _ => congrArg Prod.fst).isVariable

theorem sum_mark_le {e : ι → Controls ℓ → UnitAddCircle} {S : ι → Set ℕ} (h : IsPairing C Λ) (v : IsVariable N (coefficient 0 n b)) (f : Finitary δ)
    (apart : Pairwise (Disjoint on S)) (d : ∀ i, DependsOn δ (S i)ᶜ) (d' : ∀ i, DependsOn (e i) (S i)) (s : ∀ i, Scrambles N ε (e i)) :
    ∑ i, Λ (c.mark N n b (δ + e i)) ≤ C * (√(Fintype.card ι) + Fintype.card ι * slack c N ε) := by
  simpa only [Lead.mark, Pi.add_def, add_assoc] using sum_le c (S := (.inr '' S ·)) h (isVariable_shifted v f)
    (fun _ _ n => (disjoint_image_iff Sum.inr_injective).2 (apart n)) (fun i => shifted_apart (d i)) (fun i => dependsOn_controls (d' i))
    fun i => (s i).controls

theorem bessel {b : ι → Fin s → ℤ_[ℓ]} {δ : ι → Controls ℓ → UnitAddCircle} (h : IsPairing C Λ) (v : ∀ i, IsVariable N (coefficient 0 n (b i)))
    (f : ∀ i, Finitary (δ i)) (u : NearUniform ε fun x i => lead (ℓ ^ N) (δ i x)) :
    ∑ i, Λ (c.mark N n (b i) (δ i)) ≤ C * (√(Fintype.card ι) + Fintype.card ι * slack c N ε) := by
  classical
  refine (le_or_gt (1 / 2) ε).elim (sum_le_trivial c h _) fun small => ?_
  have card : Nat.card (ι → ZMod (ℓ ^ N)) = ℓ ^ (N * Fintype.card ι) := by simp [pow_mul]
  obtain ⟨ρ, r, d, rare⟩ := u.exists_reads small card (dependsOn_univ _)
  refine sum_le_of_free c (x := fun i => coefficient 0 n (b i)) (e := fun i x => δ i (x ∘ .inr)) (ρ := fun i x => ρ (x ∘ .inr) i) h (zero_add N)
    (by have := u.nonneg; push_cast; positivity) (fun i => isVariable_shifted (v i) (f i))
    ⟨fun i => ((v i).2.pair r.1.controls).map fun a => lead _ (ℓ ^ 0 • a.1) + a.2 i, fun i w => ?_⟩ fun i => ?_
  · obtain ⟨γ, g, q⟩ := exists_gate_add r.controls card (dependsOn_controls d) (Pi.single i w)
    exact ⟨γ, fun ω => by simp +contextual [g.fix (coefficient_apart univ) disjoint_compl_left, q, add_assoc]⟩
  · rw [← unif_controls ((u.1.pair r.1).map fun a => a.1 ≠ a.2)] at rare
    refine le_trans ?_ rare
    exact measureReal_mono fun x n e => n (by simpa using congrFun e i)

theorem bounded (C : ℝ) (p : 0 < η) : ∃ d : ℕ, ∃ ε > 0, ∀ᶠ N in atTop, ∀ {Λ n s δ} {b : Fin s → ℤ_[ℓ]} (e : Fin d → Controls ℓ → UnitAddCircle)
    (S : Fin d → Set ℕ), IsPairing C Λ → IsVariable N (coefficient 0 n b) → Finitary δ → Pairwise (Disjoint on S) → (∀ i, DependsOn δ (S i)ᶜ) →
      (∀ i, DependsOn (e i) (S i)) → (∀ i, Scrambles N ε (e i)) → ∃ i, Λ (c.mark N n b (δ + e i)) < η := by
  obtain ⟨ε, e, small⟩ := slack_small c C (half_pos p)
  obtain ⟨d, large, pos⟩ := (((tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop (2 * C)).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨d ^ 2, ε, e, small.mono fun N small Λ n s δ b e S h v f apart a a' s => ?_⟩
  by_contra! no
  have := (Finset.sum_le_sum fun i _ => no i).trans (sum_mark_le c h v f apart a a' s)
  simp at this
  linarith [mul_le_mul_of_nonneg_left large pos.le, mul_lt_mul_of_pos_left small (pow_pos pos 2)]

theorem hides_mark {e} (h : IsPairing C Λ) (i : Ignores R S Λ) (inf : S.Infinite) (v : IsVariable N (coefficient 0 n b)) (f : Finitary δ)
    (d : DependsOn δ Sᶜ) (d' : DependsOn e S) (s : Scrambles N ε e) : Λ (c.mark N n b (δ + e)) ≤ C * slack c N ε := by
  simpa only [Lead.mark, Pi.add_def, add_assoc] using hides c h (inf.image Sum.inr_injective.injOn) i (isVariable_shifted v f) (shifted_apart d)
    (dependsOn_controls d') s.controls

instance : Scrambling c where
  bessel := bessel c
  sum_le := sum_mark_le c
  hides := hides_mark c
  offsets C _ p := (bounded c C p).imp fun _ ⟨_, e, H⟩ => H.mono fun _ H _ _ _ _ _ K h v f apart d fine =>
    H _ (fun i => (K i).digits) h v f (fun _ _ n => Finset.disjoint_coe.2 (apart n)) d (fun i => (K i).dependsOn_offset)
      fun i => scrambles_offset _ (fine i) e.le
  hides_mul C a₁ a₀ p η q := by
    obtain ⟨ε, e, small⟩ := slack_small c C q
    filter_upwards [small, scrambles_mul (ℓ := ℓ) a₁ a₀ p ε e] with N small H Λ n s b K a h i v fine m
    simpa using (hides_mark c (δ := 0) h i infinite_univ v (.const _) (fun _ _ _ => rfl) (dependsOn_univ _) (H K a fine m)).trans_lt small
  rational := by
    refine (relation_linear (ℓ := ℓ) Unit).imp fun A rel C η p => ?_
    obtain ⟨d, ε, e, H⟩ := bounded c C p
    have o : (1 : ℝ) < ℓ := mod_cast Fact.out (p := 1 < ℓ)
    filter_upwards [H, eventually_gt_atTop 0, (tendsto_pow_atTop_atTop_of_one_lt o).inv_tendsto_atTop.eventually_le_const e]
      with N H pos small Λ n s b α J h v holds
    choose K k using fun i : Fin d => Control.exists_digits (ℓ := ℓ) (.Ico (i * J) (i * J + J) : Finset ℕ)
    by_contra no
    refine (H (δ := 0) (fun i x => (K i).u x • α) (fun i => (K i).digits) h v (.const _) ((pairwise_disjoint_on _).2 fun i j l => ?_)
      (fun _ _ _ _ => rfl) (fun i => dependsOn_map (K i).dependsOn_u (· • α)) fun i => ?_).elim fun i l => l.not_ge (by simpa using holds _ (by simp [k]))
    · have := Nat.mul_le_mul_right J (show i.1 + 1 ≤ j from l); simp [k, disjoint_left]; grind
    obtain u | ⟨q, n, b, near⟩ := rel N pos (fun _ : Unit => K i) (fun _ _ => α) Subsingleton.pairwise
    · exact NearUniform.scrambles (by simpa using (u.equiv (.funUnique ..)).mono small) ((K i).reads_u.1.map (· • α))
    refine (no ⟨(q ()).natAbs, Int.natAbs_pos.2 fun e => n (funext fun _ => e), by zify; exact b _, ?_⟩).elim
    simpa [norm_natAbs_smul, Control.U, k] using near ()

end GaussianFoundations.SlidingFunctions.BesselInequality
