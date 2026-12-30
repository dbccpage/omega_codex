import Gln.GaussianModel.SteinbergForms.FilledFibre.Schwarz.GenericStep
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.MaximumPrinciple
import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.CompactMonodromyBumps

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms MeasureTheory Filter Set SteinbergForms.Leaf SteinbergForms.Leaf.Potential
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G]

namespace Schwarz
variable (v : Leaf.Vertex m) {A₀ A : Leaf.Annulus} {V₀ V : Finset Rim} {W : Finset (Fin 2 × (Fin (m + 1) → ℚ_[ℓ]))} {D : Divisor (m + 1)} {β : Rim →₀ ℝ}
  {μ s l t E E' : ℝ} {B Y Ω Ω' T : Set (Pt (m + 1))} {c c' : ℝ≥0}

theorem zone_subset (h : Y ⊆ B) (l : c' ≤ c) : Y ∩ A.zone 0 W c ⊆ B ∩ A.zone 0 W c' := fun _ i => ⟨h i.1, i.2.1, fun w j => l.trans (i.2.2 w j)⟩

structure Under (𝒜 : Set (Set (Pt (m + 1)))) (Ω T : Set (Pt (m + 1))) (E t : ℝ) (Ψ f : Pt (m + 1) → ℝ) : Prop where
  rough : ∀ U ∈ 𝒜, Affinoid U → U ⊆ Ω → Rough U f E
  le : ∀ z ∈ Ω, f z ≤ Ψ z
  low : ∀ z ∈ Ω, z ∈ T → f z ≤ Ψ z - t

theorem Under.mono {𝒜 Ψ f} (h : Under 𝒜 Ω T E t Ψ f) (l : Ω' ⊆ Ω) (e : E ≤ E') : Under 𝒜 Ω' T E' t Ψ f :=
  ⟨fun U i a k => (h.rough U i a (k.trans l)).mono e, fun z i => h.le z (l i), fun z i => h.low z (l i)⟩

theorem maximum (A₀) (b : Leaf.Bounded Y) (poles : HasPoles W D) (pc : 0 < c) (pμ : 0 < μ) (Θ : ℝ) {ε : ℝ} (e : 0 < ε) : ∃ B ⊇ Y, Leaf.Bounded B ∧
    ∃ c' ∈ Ioc 0 c, ∀ 𝒜 ∈ Potential.fine B, ∃ E > 0, ∀ A V β, Suits A₀ V₀ μ A V β → ∀ F : Rim → _, (∀ c ∈ V, Grids.Primitive (F c)) → ∀ f M,
      (∀ U ∈ 𝒜, Affinoid U → U ⊆ B ∩ A.zone 0 W c' → Rough U f E) → (∀ z ∈ B ∩ A.zone 0 W c', f z ≤ lg (v.bound D β z) + M + Θ ∧
        (z.base ∉ A.set μ ∨ (∃ c ∈ V, z ∈ (v.over c).piece (F c) 0) → f z ≤ lg (v.bound D β z) + M)) →
      ∀ z ∈ Y ∩ A.zone 0 W c, f z ≤ lg (v.bound D β z) + M + ε := by
  classical
  obtain ⟨B, sub, bd, c', pc', H⟩ := v.rough_le A₀ b W Θ pc e
  refine ⟨B, sub, bd, c', pc', fun 𝒜 fine => (H 𝒜 fine).imp fun E => .imp_right fun H A V β S F prim f M rough le => ?_⟩
  choose! Ψ toric same using show ∀ c ∈ β.support, ∃ Ψ ∈ v.toric A (A.edges ∪ V.image fun c => (c.centre, c.depth)) W,
      ∀ z : Pt (m + 1), z.base ∈ A.set 0 → Ψ z = lg (c.size z.base) from fun c i => by
    obtain k | k | k := S.flat c i
    · exact ⟨_, Submodule.subset_span (.inr (.inr (.inr ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ k), rfl⟩))), fun _ _ => rfl⟩
    · exact ⟨_, Submodule.subset_span (.inr (.inr (.inl ⟨c.centre, fun i => by simpa using k _ i, rfl⟩))), fun z i => congrArg _ (max_eq_left (k _ i)).symm⟩
    · exact ⟨_, Submodule.smul_mem _ (-c.depth : ℝ) (Submodule.subset_span (.inl rfl)), fun z i => by simp [Rim.size, k _ i]⟩
  obtain ⟨Φ, toric, eq⟩ : ∃ Φ ∈ v.toric A (A.edges ∪ V.image fun c => (c.centre, c.depth)) W, ∀ z ∈ B ∩ A.zone 0 W c', Φ z = lg (v.bound D β z) + M := by
    refine ⟨_, add_mem (add_mem (sum_mem fun l i => Submodule.smul_mem _ (D l) (Submodule.subset_span (.inr (.inl ⟨_, poles.mem l i, rfl⟩))))
      (sum_mem fun c i => Submodule.smul_mem _ (β c) (toric c i))) (Submodule.smul_mem _ M (Submodule.subset_span (.inl rfl))), fun z i => ?_⟩
    rw [Grids.bound_eq v (bd.log_ne i.1) fun l j => pc'.1.trans_le (i.2.2 _ (poles.mem l j))]
    simp +contextual [-Finsupp.mem_support_iff, Grids.level, fun c j => same c j z i.2.1]
  refine fun z i => eq z (zone_subset sub pc'.2 i) ▸ H A _ (∏ c ∈ V, F c) f S.subset Finset.subset_union_left (by simpa [Finset.prod_eq_zero_iff] using prim)
    Φ toric rough (fun z i => eq z i ▸ ⟨(le z i).1, fun ⟨e, k, p, j⟩ => (le z i).2 ((Finset.mem_union.1 k).imp (fun k n => ?_) fun k => ?_)⟩) z i
  · have : ‖z.base - e.1‖₊ = pw e.2 := (Grids.centre_eq ⟨v.basis, v.height, e.1, e.2, p⟩ z).trans (by simpa using j.2.1 none)
    obtain rfl | k := Finset.mem_insert.1 k
    exacts [pμ.not_ge (by simpa using this.ge.trans n.1), pμ.not_ge (by simpa using (n.2 e k).trans this.le)]
  · obtain ⟨c, n, rfl⟩ := Finset.mem_image.1 k
    exact ⟨c, n, Grids.piece_dvd _ (Finset.dvd_prod_of_mem F n) j⟩

variable (K Γ G A₀ V₀ W D μ s l t) in
def Holds (M : ℝ) : Prop := ∀ Y : Set (Pt (m + 1)), Leaf.Bounded Y → ∀ c > 0, ∃ B ⊇ Y, Leaf.Bounded B ∧ ∃ c' ∈ Ioc 0 c, ∀ 𝒜 ∈ Potential.fine B, ∃ E > 0,
  ∀ A V β (d : Side → ℝ), Suits A₀ V₀ μ A V β → (∀ k, 0 < d k) → (∀ k ∈ sides V, Sum.elim (Divisor.deg D) β k + s ≤ l * d k) →
    ∀ L : Setting K (m + 1) Γ G, ∀ᶠ X in L.long v V, ∀ f, Under 𝒜 (B ∩ A.zone 0 W c') {z | z ∈ X.tubes d t ∨ z.base ∉ A.set μ} E t (lg ∘ v.bound D β) f →
      ∀ z ∈ Y ∩ A.zone 0 W c, f z ≤ lg (v.bound D β z) + M

variable {v} in
theorem Holds.mono {M M'} (h : Holds K Γ G v A₀ V₀ W D μ s l t M) (le : M ≤ M') : Holds K Γ G v A₀ V₀ W D μ s l t M' := by
  unfold Holds at h ⊢; grw [← le]; exact h

theorem eventually_step (poles : HasPoles W D) (nef : 0 ≤ Divisor.deg D) (pμ : 0 < μ) (ps : 0 < s) (pl : 0 < l) (pt : 0 < t) : ∀ᶠ γ in nhds 0, 0 < γ →
    ∀ M, 4 * γ - (1 - l) * t ≤ M → Holds K Γ G v A₀ V₀ W D μ s l t M → Holds K Γ G v A₀ V₀ W D μ s l t (M - γ / 2) := by
  obtain ⟨Q, bQ, aQ, co⟩ := exists_cocompact v A₀
  obtain ⟨R, near, aff⟩ := around_bounded bQ
  obtain ⟨C, -, gain⟩ := exists_gain v bQ aQ (fine_subset near) A₀ V₀ pμ
  filter_upwards [(tendsto_id.const_mul (C + 8)).eventually_lt_const (u := s) (by simpa)] with γ (small : (C + 8) * γ < s) pγ M low old Y b c pc
  obtain ⟨B₁, s₁, b₁, c₁, p₁, max⟩ := maximum (V₀ := V₀) v A₀ b poles pc pμ γ (div_pos pγ four_pos)
  obtain ⟨N, cN, mem⟩ := bQ.exists_isCompact b₁
  obtain ⟨r, pr, gain⟩ := gain W c₁ p₁.1
  obtain ⟨B, sub, bd, c', pc', old⟩ := old _ (b₁.union (aff.1.compact_smul cN)) _ (lt_min p₁.1 pr)
  obtain ⟨⟨s₂, s₃⟩, l₁, l₂⟩ := And.intro (union_subset_iff.1 sub) (le_min_iff.1 pc'.2)
  refine ⟨B, s₁.trans s₂, bd, c', ⟨pc'.1, l₁.trans p₁.2⟩, fun 𝒜 fine => ?_⟩
  obtain ⟨E₁, e₁, max⟩ := max 𝒜 (fine_mono s₂ fine)
  obtain ⟨E₂, e₂, old⟩ := old 𝒜 fine
  obtain ⟨O, o, H⟩ := fine_iff.1 (fine_mono s₃ fine)
  obtain ⟨κ, pκ, peaks⟩ := peaks_of_fine (fine_iff (P := fun U => ∀ g ∈ N, g • U ∈ 𝒜) |>.2 ⟨_, close_smul aff.1 cN o, fun x i U k g j =>
    H _ (smul_mem_smul j i) _ (forall_mem_image.2 fun z i => k z i g j)⟩)
  refine ⟨E₁ ⊓ E₂ ⊓ γ / 24 / κ, by positivity, fun A V β d S pd le L => ?_⟩
  choose! F prim gain using gain A V β S
  choose F' prim' co using fun c => exists_piece _ (co c)
  filter_upwards [Setting.eventually_class (p := fun c z => z ∈ (v.over c).piece (F c) 0) fun c i => Grids.piece_mem (prim c i), old A V β d S pd le L]
    with X cls old f h z i
  replace old := old f (h.mono .rfl (inf_le_left.trans inf_le_right))
  refine (max A V β S _ (fun c i => (prim c i).mul (prim' c)) f (M - 3 / 4 * γ) (h.mono (zone_subset s₂ l₁) (inf_le_left.trans inf_le_left)).rough
    (fun x i => ?_) z i).trans (by linarith)
  have j := zone_subset s₂ l₁ i
  refine ⟨by linarith [old x (zone_subset subset_union_left inf_le_left i)], Or.rec (fun n => by linarith [show _ ≤ lg _ - t from h.low x j (.inr n), mul_pos pl pt]) fun ⟨c, mc, k⟩ => ?_⟩
  obtain ⟨g, x, xQ, rfl⟩ : ∃ g : Matrix.SpecialLinearGroup (Fin (m + 1)) ℚ_[ℓ], ∃ y ∈ Q, x = g • y :=
    let ⟨g, k⟩ := co c (Grids.piece_dvd _ (dvd_mul_left ..) k) (S.subset i.2.1); ⟨g⁻¹, _, k, by simp⟩
  have gN := mem g x xQ i.1
  obtain ⟨P, (sP : P ⊆ R), -, -, zone, margin, flat, gain⟩ := gain c mc X.toGrid (fun z ⟨u, e, i⟩ => e ▸ cls u z i) 1 (Sum.elim (Divisor.deg D) β ∘ c.side)
    d l pl t pt γ pγ.le (by simp) pd (fun k => by simp; linarith [le _ (c.side_mem mc k)]) x ⟨xQ, by simpa using Grids.piece_dvd _ (dvd_mul_right ..) k⟩
    (by simpa only [Shtuka.wall_sl_smul (bQ.log_ne xQ)] using i.2.2)
  have move {z} (i : z ∈ P) : g • z ∈ N • R ∩ A.zone 0 W r := ⟨smul_mem_smul gN (sP i), (Grids.zone_steady ..).2 g z (zone i)⟩
  have into {z} (i : z ∈ P) := zone_subset s₃ l₂ (move i)
  have top {z} (i : z ∈ P) : f (g • z) ≤ lg (v.bound D β z) + M := Grids.bound_smul v (aff.1.log_ne (sP i)) g ▸
    old _ (zone_subset subset_union_right inf_le_right (move i))
  have har := harmonic_of_logs (neg_mem (flat D poles))
  obtain ⟨a, ha⟩ := (harmonic_of_logs (flat D poles)).bdd
  have pk := peaks (fun z => f (g • z)) (6 * (γ / 24 / κ)) (by positivity) P sP ⟨a + M + ∑ k, Sum.elim (Divisor.deg D) β (c.side k), forall_mem_image.2 fun z i => by
    linarith [top i, ha z i, show rise v c (Sum.elim (Divisor.deg D) β ∘ c.side) z ≤ ∑ k, Sum.elim (Divisor.deg D) β (c.side k) from
      Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (k.rec (S.holds c mc).2 nef) (margin z i k).2]⟩ fun U l k => .of_rough
    (fun a => ((h.rough _ (k g gN) (a.smul g) (forall_mem_image.2 fun _ i => into (l i))).mono inf_le_right).smul) (by positivity)
  have := gain (fun z => f (g • z) + -(lg (v.bound D β z) - rise v c (Sum.elim (Divisor.deg D) β ∘ c.side) z)) (κ * (6 * (γ / 24 / κ))) M
    (fun T e G k x i => by simpa only [add_assoc, Pi.neg_apply] using pk T e _ (har.add k) x i) fun z i => ⟨by linarith [top i], fun k => by
      have := h.low _ (into i) (.inl (by simpa using k.2))
      rw [Function.comp, Grids.bound_smul v k.1.1] at this; rw [rise_eq v k.1]; linarith⟩
  rw [mul_left_comm, mul_div_cancel₀ _ pκ.ne', rise_eq v ((Vertex.sl_smul_mem_piece ..).1 k)] at this
  rw [Grids.bound_smul v (bQ.log_ne xQ)]; linarith

end Schwarz

theorem schwarz (two : 2 ≤ m) (v : Leaf.Vertex m) (A₀ : Leaf.Annulus) {V₀ : Finset Rim} (_ : V₀.Nonempty) {Y : Set (Pt (m + 1))} (b : Leaf.Bounded Y) {W}
    {D : Divisor (m + 1)} (poles : HasPoles W D) (nef : 0 ≤ Divisor.deg D) {c : ℝ≥0} {μ s l ε t : ℝ} (pc : 0 < c) (pμ : 0 < μ) (ps : 0 < s) (hl : l ∈ Ioo 0 1)
    (pε : 0 < ε) (pt : 0 < t) : ∃ B ⊇ Y, Leaf.Bounded B ∧ ∃ c' ∈ Ioc 0 c, ∀ 𝒜 ∈ Potential.fine B, ∃ E > 0, ∀ A V β (d : Side → ℝ), Suits A₀ V₀ μ A V β →
      (∀ k, 0 < d k) → (∀ k ∈ sides V, Sum.elim (Divisor.deg D) β k + s ≤ l * d k) → ∀ L : Setting K (m + 1) Γ G, ∀ᶠ X in L.long v V, ∀ f : Pt (m + 1) → ℝ,
        (∀ U ∈ 𝒜, Affinoid U → U ⊆ B ∩ A.zone 0 W c' → Rough U f E) → (∀ z ∈ B ∩ A.zone 0 W c', f z ≤ lg (v.bound D β z)) →
        (∀ z ∈ B ∩ A.zone 0 W c', z ∈ X.tubes d t ∨ z.base ∉ A.set μ → f z ≤ lg (v.bound D β z) - t) →
        ∀ z ∈ Y ∩ A.zone 0 W c, f z ≤ lg (v.bound D β z) - (1 - l) * t + ε := by
  obtain ⟨γ, pγ, small, step⟩ := ((eventually_le_nhds (div_pos pε four_pos)).and
    (Schwarz.eventually_step (K := K) (Γ := Γ) (G := G) (A₀ := A₀) (V₀ := V₀) v poles nef pμ ps hl.1 pt)).exists_gt
  have H (k : ℕ) : Schwarz.Holds K Γ G v A₀ V₀ W D μ s l t (max (ε - (1 - l) * t) (-(k * (γ / 2)))) := by
    induction k with
    | zero => exact fun Y b c p => ⟨Y, .rfl, b, c, ⟨p, le_rfl⟩, fun _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ _ _ => .of_forall fun _ _ h z i =>
        le_add_of_le_of_nonneg (h.le z i) (by simp)⟩⟩
    | succ k h => exact (step pγ _ (le_max_of_le_left (by linarith)) h).mono (by rw [← max_sub_sub_right]; push_cast; exact max_le_max (by linarith) (by linarith))
  obtain ⟨k, big⟩ := exists_lt_nsmul (half_pos pγ) ((1 - l) * t)
  obtain ⟨B, sub, bd, c', p, H⟩ := (H k).mono (max_le le_rfl (by rw [nsmul_eq_mul] at big; linarith)) Y b c pc
  exact ⟨B, sub, bd, c', p, fun 𝒜 i => (H 𝒜 i).imp fun E => .imp_right fun H A V β d S pd le L => (H A V β d S pd le L).mono fun X H f x y w z i => by
    linarith [H f ⟨x, y, w⟩ z i]⟩

end SteinbergForms.Filling
