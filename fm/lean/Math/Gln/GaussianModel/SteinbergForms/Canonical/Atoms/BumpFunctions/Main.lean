import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.BumpFunctions.UniformAtom
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.BumpFunctions.Bumps
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.BumpFunctions.AtomlessMeasure

noncomputable section
namespace SteinbergForms.Canonical.Share
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling SteinbergForms.Atom Canonical.Graph
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open Tame (wt)
open Cover (Framed)
open Cover.Points (step Spreads)
open scoped MatrixGroups Function

theorem exists_many {k N : ℕ} {x : Fin k → ℝ} {δ : ℝ} (small : ∀ p, x p ≤ δ) (p : 0 < δ) (l : N * δ ≤ 8⁻¹) (big : 4⁻¹ ≤ ∑ p, x p) :
    ∃ f : Fin N ↪ Fin k, ∀ a, (8 * (k + 1 : ℝ))⁻¹ ≤ x (f a) := by
  have few : k * (8 * (k + 1 : ℝ))⁻¹ < 8⁻¹ := by field_simp; linarith
  have pos : 0 < (8 * (k + 1 : ℝ))⁻¹ := by positivity
  generalize (8 * (k + 1 : ℝ))⁻¹ = m at *
  refine (Function.Embedding.exists_of_card_le_finset (α := Fin N) (s := {p | m ≤ x p}) (le_of_not_ge fun h => ?_)).imp fun f h a => by simpa using h ⟨a, rfl⟩
  have := big.trans (Finset.sum_le_sum (g := fun p => (if m ≤ x p then δ else 0) + m) fun p _ => by split <;> linarith [small p])
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.card_fin] at this
  grw [h, Fintype.card_fin] at this; linarith

theorem prob_cover {P : Type} (w : Weight P) [w.IsMean] {k} {A B : Set P} {S : Fin k → Set P} (h : ∀ y, y ∉ A → y ∉ B → ∃ p, y ∈ S p) :
    1 ≤ w.prob A + w.prob B + ∑ p, w.prob (S p) := by
  have (s : Finset (Fin k)) : w.prob (⋃ p ∈ s, S p) ≤ ∑ p ∈ s, w.prob (S p) := s.induction_on (by simp) fun _ _ m h => by
    rw [Finset.set_biUnion_insert, Finset.sum_insert m]; exact (w.prob_union_le ..).trans (add_le_add le_rfl h)
  grw [← this, ← w.prob_union_le, ← w.prob_union_le]
  exact le_trans (by simp) (w.prob_mono (s := .univ) fun y _ => by have := h y; simp; tauto)

variable [SteinbergRankThree.Datum] {n j k : ℕ} [n.AtLeastTwo] {G R : Type} [Group G] [TopologicalSpace G] {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {φ : G × SL(n, ℚ_[ℓ]) → R}

section
variable {K : Lin} [Tensor K] [ValuedField K] {I O : Type} {𝒰 : Ultrafilter I} {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Leaf.Roots SteinbergRankThree.Half.Cl}
  {Y : Filled Γ V out y} {M b θ : ℝ} {e : Fin k → Y.Pt → Bop V.K} {D B : Fin k → Set R} (h : ∀ p, Bump j φ (D p) (B p) Y M b θ (e p)) (d : Pairwise (Disjoint on B))
include h d

theorem len_bumps : ∀ᶠ x in Y.large, Flat x → ∀ w p, Spot (rung M) Y (.diagonal (step j)) x w → φ w ∈ B p → ∀ s ≤ θ, ((∑ q, e q) x).len s = (e p x).len s := by
  filter_upwards [eventually_all.2 (h · |>.deep)] with x h flat w p spot m s l
  have : Deep s ((∑ q, e q) x - e p x) := by
    rw [Finset.sum_apply, ← Finset.sum_erase_eq_sub (f := (e · x)) (Finset.mem_univ p)]
    exact Finset.sum_induction _ (Deep s) (fun _ _ => .add) .zero fun q i => (h q flat w spot ((d (Finset.ne_of_mem_erase i)).notMem_of_mem_right m)).mono l
  have z : ((∑ q, e q) x - e p x).len s = 0 := this.len
  have a := Bop.len_le_add s (e p x) ((∑ q, e q) x)
  rw [← neg_sub, Bop.len_neg] at a; linarith [Bop.len_le_add s ((∑ q, e q) x) (e p x)]

theorem mul_bumps {p q} (ne : p ≠ q) : ∀ᶠ y in Y.gauss.mean.ae, (e p y * e q y).lattice ≤ ball θ := by
  filter_upwards [Y.gauss.ae_le (eventually_all.2 (h · |>.deep)), eventually_all.2 (ae_deep <| h · |>.integral), (h p).unit, ae_flat] with y deep int ⟨spot, _⟩ flat
  rw [← Bop.deep_iff]; by_cases m : φ (position j Y M y) ∈ B p
  exacts [(int p).mul (deep q flat _ spot ((d ne).notMem_of_mem_left m)), (deep p flat _ spot m).mul (int q)]

end

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] {H : DimGroup} {act : G × SL(n, ℚ_[ℓ]) →* H} [TopologicalSpace R]
  [T2Space R] [CompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R] [MulAction H R] [ContinuousSMul H R] [MeasurableSpace (G × SL(n, ℚ_[ℓ]))]
  [OpensMeasurableSpace (G × SL(n, ℚ_[ℓ]))] {μ : MeasureTheory.Measure (G × SL(n, ℚ_[ℓ]))} [MeasureTheory.IsFiniteMeasure μ]

variable (j Γ φ act μ) in
structure Forgets : Prop where
  embeds : Embeds Γ
  spreads : Spreads Γ μ
  continuous : Continuous φ
  left : ∀ γ ∈ Γ, ∀ w, φ (γ * w) = φ w
  right (w u) (c : SL(n, ℚ_[ℓ])) : Matrix.diagonal (step j) * c.1 = u.2.1 * .diagonal (step j) → φ (w * (u.1, c)) = (act u)⁻¹ • φ w
  null (q) : μ.map φ {q} = 0

variable {Λ : Type} {l : Filter Λ} {K : Λ → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {I O P : Λ → Type} {𝒰 : ∀ i, Ultrafilter (I i)}
  {V : ∀ i, ValuedPow (𝒰 i) 1 (K i)} {out : ∀ i, I i → O i} {z : ∀ i, O i → Leaf.Roots SteinbergRankThree.Half.Cl} {Y : ∀ i, Filled Γ (V i) (out i) (z i)} [∀ i, MulAction H (P i)]
  {S : ∀ i, Variety (V i).K H (P i)} {pt : ∀ i, (Y i).Pt → P i} {F : ∀ i, Framed (Y i).toFibre (S i) (pt i)} {M : Λ → ℝ} {c : ℝ}

set_option maxHeartbeats 400000 in
theorem Rules.atoms (h : Rules (𝓝[>] 0) j act l F M) (op : (𝓝 1).map act = 𝓝 1) (f : Forgets j Γ φ act μ) (big : (10 * n) ^ 6 ≤ ℓ)
    (near : ∀ {P}, Nearby j Γ @P → ∀ᶠ i in l, P (Y i) (M i)) (far : Tendsto M l atTop) (pc : 0 < c) :
    ∃ g > 0, ∀ N, ∃ b > 0, ∃ᶠ ψ : Cell H in H.thin, ∃ m > 0, ∀ᶠ i in l, ∃ e : Fin N → _, ((∀ k, (Y i).gauss.Integral (wt n b) (e k)) ∧ (∀ k, Off (Y i).sites (e k)) ∧
      Pairwise fun k l => ∀ᶠ y in (Y i).gauss.mean.ae, (e k y * e l y).lattice ≤ ball (c * M i)) ∧ ∀ k, m ≤ (Y i).gauss.mean.prob {y | g * ψ.area * (c * M i) ≤
        len (((Y i).act (wt n 1) (wt n (1 + 2 * b)) (e k * e k)).act (lat ((Y i).frame _))) (twist (c * M i) (lat ((Y i).frame _)) ⊔ sub ((F i).Z _ (pt i y) ψ))} := by
  obtain ⟨g, pg, η, pη, C, h⟩ := h.local op
  obtain ⟨r, power⟩ := exists_nat_ge (5 * c)
  have pb : 0 < (r + 1) * (2 * (ℓ : ℝ) ^ j) := by have := Leaf.ell_gt_zero; positivity
  have bumps {D B} (x : IsClosed D) (o : IsOpen B) (sub : D ⊆ B) : ∀ᶠ i in l, ∃ e, Bump j φ D B (Y i) (M i) ((r + 1) * (2 * ℓ ^ j)) (c * M i) e := by
    filter_upwards [near (nearby_bump j f.embeds f.continuous f.left x big o sub), far.eventually_ge_atTop 0] with i ⟨_, h⟩ p using ⟨_, (h.pow r).mono (by nlinarith)⟩
  generalize (r + 1) * (2 * (ℓ : ℝ) ^ j) = b at pb bumps
  refine ⟨g / 3, by positivity, fun N => ⟨b, pb, ?_⟩⟩
  obtain ⟨δ, pδ, δη, δ4, δN⟩ := ((eventually_le_nhds pη).and ((eventually_le_nhds (show (0 : ℝ) < 4⁻¹ by simp)).and
    (((continuous_const_mul (N : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const (show (0 : ℝ) < 8⁻¹ by simp)))).exists_gt
  obtain ⟨k, U, D, B, sets, d, most, shift⟩ := exists_pieces f.null pδ H
  choose oU cD oB DB small using sets
  refine Frequently.filter_mono (Eventually.frequently ?_) (tiles_le le_rfl)
  rw [tiles, eventually_map, eventually_curry_iff]
  filter_upwards [h, mem_inf_of_left (tendsto_comap.eventually (eventually_smallSets_subset.2 shift))] with ψ ⟨W, σ, supp, h⟩ tiny
  filter_upwards [h 1 one_pos (1 + 2 * b) (by positivity)] with τ h
  refine ⟨(8 * (k + 1))⁻¹, by positivity, ?_⟩
  filter_upwards [h, eventually_all.2 fun p => bumps (cD p) (oB p) (DB p), (far.const_mul_atTop pc).eventually_ge_atTop 3,
    eventually_all.2 fun p => near (nearby_prob j f.embeds f.continuous f.left (cD p) big f.spreads (small p)),
    near (nearby_prob j f.embeds f.continuous f.left (isOpen_iUnion oU).isClosed_compl big f.spreads most)] with i ⟨T, h⟩ bump large small most
  choose e bump using bump
  generalize c * M i = θ at bump large
  obtain ⟨s, lo, hi⟩ := exists_rat_btwn (show θ / 3 < θ / 2 by linarith)
  have two (p) := two_mul b ▸ (bump p).mul (bump p)
  have int : (Y i).gauss.Integral (wt n (2 * b)) (∑ p, e p * e p) := .sum fun p _ => (two p).1
  replace h := h (D := s) (mod_cast (by linarith : (1 : ℝ) ≤ s)) int <| by
    have := prob_cover (Y i).gauss.mean (k := 0) (S := fun _ => ∅) (A := {x | φ (position j (Y i) (M i) x) ∈ (⋃ p, U p)ᶜ})
      (B := {x | φ (position j (Y i) (M i) x) ∈ ⋃ p, U p}) fun _ a b => (a b).elim
    refine le_trans ?_ ((Y i).gauss.mean.markov (c := s / 2) (s := {x | s / 2 ≤ lenIn 0 (s / 2) ((∑ p, e p * e p) x)}) (fun _ => len_nonneg ..) fun _ => id)
    rw [mul_comm]; refine mul_le_mul_of_nonneg_right (le_trans (by rw [Fin.sum_univ_zero] at this; linarith)
      (Weight.prob_mono_ae _ (s := {x | φ (position j (Y i) (M i) x) ∈ ⋃ p, U p}) ?_)) (by linarith)
    filter_upwards [(Y i).gauss.ae_le (len_bumps two d), eventually_all.2 (two · |>.unit), ae_flat, ae_deep int] with x same unit flat deep m
    obtain ⟨p, m⟩ := Set.mem_iUnion.1 m
    replace m := one_smul H (φ _) ▸ shift.self_of_nhds p _ m
    rw [lenIn_deep deep, same flat _ p (unit p).1 (DB p m) _ (by linarith), Bop.len, (unit p).2 m, len_ball_ball (by linarith)]; simp
  generalize eq : {y | ∃ a, (Y i).gauss.Integral (wt n (1 + 2 * b - 1)) a ∧ _} = bad at h
  obtain ⟨ι, many⟩ := exists_many (x := fun p => (Y i).gauss.mean.prob {y | y ∉ bad ∧ φ (position j (Y i) (M i) y) ∈ U p})
    (fun p => (Weight.prob_mono _ fun _ m => by simpa using shift.self_of_nhds p _ m.2).trans (small p)) pδ δN (by
      linarith [prob_cover (Y i).gauss.mean (A := bad) (B := {x | φ (position j (Y i) (M i) x) ∈ (⋃ p, U p)ᶜ})
        (S := fun p => {y | y ∉ bad ∧ φ (position j (Y i) (M i) y) ∈ U p}) fun _ a b => by simpa [a] using b])
  refine ⟨(e <| ι ·), ⟨fun _ => (bump _).1, fun _ => (bump _).2, fun _ _ ne => mul_bumps bump d (ι.injective.ne ne)⟩, fun a => (many a).trans (Weight.prob_mono_ae _ ?_)⟩
  dsimp only; generalize ι a = p; subst eq
  filter_upwards [T.tidy, T.spot] with y tidy spot ⟨good, m⟩
  have ia : (Y i).gauss.Integral (wt n (1 + 2 * b - 1)) (e p * e p) := by rw [add_sub_cancel_left]; exact (two p).1
  have le := (Y i).gauss.act_le_lattice (map_sub (wt n) .. ▸ ia) (two p).2
  simp only [(Y i).gauss_lattice] at le
  have deep : twist θ (lat ((Y i).frame (wt n (1 + 2 * b)))) ≤ ball (2 * s) := by grw [lat_le_ball, twist_ball]; exact ball_le_ball (by linarith)
  refine le_trans (le_of_not_gt fun k => good ⟨_, ia, (two p).2, (len_bumps two d).mono fun x same mem => ?_, ?_⟩)
    (len_mono_right _ (sup_le_sup_right deep _) ⟨θ, le_sup_of_le_left ((twist θ).mono le)⟩)
  swap; · exact k.trans_le (by linarith only [mul_le_mul_of_nonneg_left lo.le (mul_nonneg pg.le (τ • ψ).area_nonneg)])
  obtain ⟨u, w, c, eq, spot⟩ := spot x mem
  exact (same (fun _ => ((tidy x mem).ord _).trans (by simp [(Y i).gauss_height])) _ p spot (DB p (f.right _ u c eq ▸ tiny (supp u w) p _ m)) _ (by linarith)).le

end SteinbergForms.Canonical.Share
