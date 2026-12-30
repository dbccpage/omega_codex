import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.SharpSchwarz.ProductReadings
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.DiagonalSchwarz.Main

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergForms.Leaf.Potential (lg)
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G]

open Potential in
theorem Clear.exists_charts {W} {Y B : Set (Pt (m + 1))} (b : Clear W Y) (h : Leaf.Bounded B) : ∃ 𝒞 : Set (Set _), 𝒞.Finite ∧ Clear W (⋃₀ 𝒞) ∧ Y ⊆ ⋃₀ 𝒞 ∧
    (∀ V ∈ 𝒞, Affinoid V ∧ ∃ U ⊇ V, ∀ᶠ a in atTop, Nonempty (Cuts U a)) ∧ ∀ᶠ U in fine B, U ⊆ Y → U.Nonempty → ∃ V ∈ 𝒞, U ⊆ V := by
  replace h := h.union b.1
  obtain ⟨⟨c, p, off⟩, 𝒜, f, -, cov, k⟩ := And.intro b.2 (exists_atlas h)
  obtain ⟨𝒟, fin, aff, big, small⟩ := Potential.exists_cover h <| (W.eventually_all.2 fun l _ => (slow_wall h l.1 l.2).le_or_ge (half_lt_self p)).and <|
    fine_of (R := fun p => ∀ j ∈ 𝒜, p.1 ∈ j.1 → p.2 ∈ j.2) <| f.eventually_all.2 fun j m => (eventually_inf_principal (s := Prod.fst ⁻¹' j.1)).1
      (le_close (mem_inf_of_right (mem_principal_self _)) (fun _ _ m _ _ l => mem_inf_of_left (close_poly m l)) (k j m).1)
  refine ⟨{V ∈ 𝒟 | ∃ z ∈ V, z ∈ Y}, fin.sep _, sUnion_eq_biUnion ▸ .biUnion (fin.sep _) fun V ⟨m, z, i, j⟩ =>
    ⟨(aff V m).1.bounded, _, half_pos p, fun w k l o => ((aff V m).2.1 l o).resolve_left (fun e => (e z i).not_ge (off z j l o)) w k⟩,
    fun z m => let ⟨V, a, b⟩ := subset_of_around big (.inr m); ⟨V, ⟨a, z, b, m⟩, b⟩, fun V m => ?_,
    (small.filter_mono (fine_mono subset_union_left)).mono fun U ⟨V, a, b⟩ l ⟨z, m⟩ => ⟨V, ⟨a, z, b m, l m⟩, b⟩⟩
  obtain ⟨a, -, x, i, l⟩ := aff V m.1
  obtain ⟨j, u, v⟩ := cov x i
  exact ⟨a, j.2, (l · · j u v), (k j u).2.2⟩

open Potential in
theorem exists_lowers (two : 2 ≤ m) (L : Setting K (m + 1) Γ G) (v : Leaf.Vertex m) (A₀ : Leaf.Annulus) {V₀ : Finset Rim} (ne : V₀.Nonempty) {W}
    {D : Divisor (m + 1)} (poles : HasPoles W D) (nef : 0 ≤ Divisor.deg D) {μ slack l t : ℝ} (pμ : 0 < μ) (pk : 0 < slack) (hl : l ∈ Ioo 0 1) (pt : 0 < t)
    (Y : Set (Pt (m + 1))) (b : Clear W Y) : ∃ B Y₁ Y', Leaf.Bounded B ∧ Y ⊆ Y₁ ∧ Y ⊆ Y' ∧ Clear W Y' ∧ (∀ᶠ S in thin, Within S.wide Y₁ Y') ∧
      ∀ 𝒞 : Set (Set _), (∀ᶠ U in fine B, U ⊆ Y' → U.Nonempty → ∃ V ∈ 𝒞, U ⊆ V) → ∃ E > 0,
        ∀ A V β (d : Side → ℝ), Filling.Suits A₀ V₀ μ A V β → (∀ k, 0 < d k) → (∀ k ∈ sides V, Sum.elim (Divisor.deg D) β k + slack ≤ l * d k) →
          ∀ᶠ X in L.long v V, Lowers Y Y₁ {z | z ∈ X.tubes d t ∨ z.base ∉ A.set μ} 𝒞 A (v.bound D β) ((1 - l) * t / 2) t E := by
  obtain ⟨c, pc, off⟩ := b.2
  obtain ⟨B, big, h, c', ⟨p, le⟩, H⟩ := schwarz (K := K) (Γ := Γ) (G := G) two v A₀ ne b.1 poles nef pc pμ pk hl (half_pos (mul_pos (sub_pos.2 hl.2) pt)) pt
  let Y₁ := {z ∈ B | ∀ l ∈ W, c' ≤ z.wall l.1 l.2}
  obtain ⟨Y', sub, clear, -, wi⟩ := Clear.exists_within (Y := Y₁) ⟨h.subset (sep_subset ..), c', p, fun _ m => m.2⟩
  have : Y ⊆ Y₁ := fun z m => ⟨big m, fun l i => le.trans (off z m l i)⟩
  refine ⟨B, Y₁, Y', h, this, this.trans sub, clear, eventually_thin (.of_forall fun _ => .of_forall fun _ => wi), fun 𝒞 cov =>
    (H _ (cov.and (rough_bound v h poles nef))).imp fun E => .imp_right fun H A V β d su pos thick => (H A V β d su pos thick L).mono fun X H f r a b z m => ?_⟩
  rw [show B ∩ A.zone 0 W c' = above A Y₁ from Set.ext fun _ => ⟨fun m => ⟨⟨m.1, m.2.2⟩, m.2.1⟩, fun m => ⟨m.1.1, m.2, m.1.2⟩⟩] at H
  linarith [H f (fun U ⟨c, floor⟩ _ k x i => let ⟨V, a, b⟩ := c (fun _ m => sub (k m).1) ⟨x, i⟩; r V a U b k (floor su p fun z j => ⟨(k j).2, (k j).1.2⟩) x i)
    a b z ⟨m.1, m.2, off z m.1⟩]

theorem diagonal_sharp (two : 2 ≤ m) (L : Setting K (m + 1) Γ G) (v : Leaf.Vertex m) (A₀ : Leaf.Annulus) {V₀ : Finset Rim} (ne : V₀.Nonempty) {W}
    {Y : Set (Pt (m + 1))} (b : Clear W Y) {D : Divisor (m + 1)} (poles : HasPoles W D) (nef : 0 ≤ Divisor.deg D) {μ slack l θ δ : ℝ}
    (pμ : 0 < μ) (pk : 0 < slack) (hl : l ∈ Ioo 0 1) (pθ : 0 < θ) (pδ : 0 < δ) :
    ∃ B ⊇ Y, Clear W B ∧ ∃ d₀ > 0, ∃ M, ∀ P : CellParameters G, P.radius ≤ d₀ → P.loss ≤ d₀ → M ≤ P.err * P.depth → ∃ U ∈ 𝓝 (1 : G), ∀ᶠ S in thin,
      ∀ A V β (d : Side → ℝ), Filling.Suits A₀ V₀ μ A V β → (∀ k, 0 < d k) → (∀ k ∈ sides V, Sum.elim (Divisor.deg D) β k + slack ≤ l * d k) →
        ∀ E : Discs S, E.outer = S.wide → ∃ ρ > 0, ∀ᶠ X in L.long v V,
          (∀ j, X.leaves j ⊆ (X.point j).1 • U ∧ ∀ z ∈ X.piece j, z ∈ above A Y ∧ apart (X.point j).2 z ≤ ρ) →
            ∀ {T Q g e π} (Φ : Twin L L P E T B A (·.base) (v.bound D β) μ θ) (R : X.Jets d T e π), Stage.Swap T Q g → (∀ k, L.left e (Φ.fst k) = Φ.fst k) →
              (∀ j, (X.point j).1 • P.leaves.supp ⊆ L.window ∧ ∃ Z ρ, ∃ c : Cell L P E Z ρ (X.point j),
                ‖∑ k, g • c.read (Φ.snd k) * ((R j).read (Φ.fst k) * Φ.coef k)‖₊ ≤ pw θ * v.bound D β (X.point j).2) →
              ∀ x : G × Pt (m + 1), x.2 ∈ above A Y → x.1 • P.leaves.supp ⊆ L.window → ∀ t, (∀ z ∈ above A (S.ball x.2 E.inner), v.bound D β z ≤ pw t) →
                ∀ Z ⊆ T, ∀ ρ (c : Cell L P E Z ρ x),
                  Low (∑ k, op (g • (c.core * c.read (Φ.snd k)) * Φ.coef k) • Φ.fst k) (x.1 • U) (above A (S.ball x.2 E.inner)) (t + θ - δ) := by
  obtain ⟨_, _, _⟩ := And.intro L.topGroup (And.intro L.borel L.t2)
  obtain ⟨t, ⟨pt, t₁⟩, -, t₂⟩ := (Eventually.and (Ioo_mem_nhdsGT one_pos) (Ioo_mem_nhdsGT (half_pos pδ))).exists
  choose! wide mid next bdd inner big clear wi gain using exists_lowers two L v A₀ ne poles nef pμ pk hl pt
  obtain ⟨pc, lc⟩ : (1 - l) * t / 2 ∈ Ioc 0 t := ⟨half_pos (mul_pos (sub_pos.2 hl.2) pt), by nlinarith [hl.1]⟩
  generalize (1 - l) * t / 2 = c at gain pc lc
  obtain ⟨⟨N, many⟩, Y₀, y₀, c₀, -, w₀⟩ := And.intro (exists_nat_ge (θ / (c / 2))) b.exists_within
  obtain ⟨Z, rfl, zs⟩ : ∃ Z : ℕ → Set _, Z 0 = Y₀ ∧ ∀ i, Z (i + 1) = next (Z i) := ⟨Nat.rec Y₀ fun _ => next, rfl, fun _ => rfl⟩
  have cl (i) : Clear W (Z i) := i.rec c₀ fun i h => zs i ▸ clear _ h
  have mono : Monotone Z := monotone_nat_of_le_succ fun i => zs i ▸ big _ (cl i)
  replace y₀ : Y ⊆ Z N := subset_trans y₀ (mono N.zero_le)
  obtain ⟨H, fin, one, -, closed⟩ := exists_translates {1} (finite_meets L (cl N).1)
  obtain ⟨𝒞, few, C, cov, aff, small⟩ := (cl N).exists_charts (Clear.biUnion (W := ∅) (finite_Iio N) fun i _ => ⟨bdd _ (cl i), 1, by simp⟩).1
  choose! E pE gain using fun i (l : i < N) => gain _ (cl i) 𝒞 <|
    (small.filter_mono (Potential.fine_mono (subset_biUnion_of_mem (u := fun i => wide (Z i)) (mem_Iio.2 l)))).mono fun _ k s => k (s.trans (zs i ▸ mono l))
  obtain ⟨B, top, C, fx, -⟩ := C.exists_within
  have tiny {x : ℝ} (p : 0 < x) : ∀ᶠ d in 𝓝[>] 0, 100 * d ≤ x := mem_of_superset (Ioo_mem_nhdsGT (show 0 < x / 100 by positivity)) fun _ m => (le_div_iff₀' (by simp)).1 m.2.le
  obtain ⟨d₀, pd, w⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ((w₀.and (few.eventually_all.2 fun V m => eventually_apart_mem (aff V m).1)).and
    ((tiny one_pos).and ((tiny pc).and ((finite_Iio N).eventually_all.2 fun i l => tiny (pE i l)))))
  refine ⟨B, y₀.trans (cov.trans top), C, d₀, pd, (N + 2) * (θ + 1), fun P l₁ l₂ deep => ?_⟩
  obtain ⟨⟨w₀, tight⟩, ⟨e₁, e₂, e₃⟩, _, U, u, u₁, chain⟩ := And.intro (w ⟨P.radius_pos, l₁⟩).1 <| And.intro (w ⟨P.loss_pos, l₂⟩).2 <|
    And.intro P.loss_pos (exists_chain N P.leaves.step_mem)
  obtain ⟨_, _⟩ := And.intro (mul_le_of_le_one_left P.depth_pos.le P.err_mem.2.le) (show 0 ≤ N * (θ + 1) by positivity)
  have covers : Covers P B (Z N) 𝒞 := ⟨few, cov, fun V m => ⟨(aff V m).1, (subset_sUnion_of_mem m).trans top⟩, tight⟩
  refine ⟨U, u.mem_nhds u₁, ?_⟩
  filter_upwards [(finite_Iio N).eventually_all.2 fun i _ => wi _ (cl i), eventually_fits P (cl N).1 (fin.image L.toSL), eventually_fits P (cl N).1 (finite_singleton 1),
    eventually_tubes C.1 finite_empty 0 one_pos P.radius_pos, covers.eventually_patch (aff · · |>.2) (by linarith)] with S wi fits fits₁ ⟨_, _, wd, _, _, _, _⟩ patch A V β d su pos thick I o
  obtain ⟨ρ, r₁, r₂, pρ⟩ := ((fin.eventually_all.2 fun γ _ => smul_near (L.toSL γ) wd.1).and ((base_near b.1.tame I.inner_pos).and self_mem_nhdsWithin)).exists
  obtain ⟨ht, bound⟩ := eventually_bound (L := L) (v := v) (V := V) D β
  refine ⟨ρ, pρ, ?_⟩
  filter_upwards [(finite_Iio N).eventually_all.2 fun i l => gain i l A V β d su pos thick, bound, (tendsto_loss d).eventually_le_const P.loss_pos]
    with X gain bound loss fine T Q g e π Φ R sw left list x i win t' le _ sites _ cell
  have pΨ (z) (m : z ∈ above A B) : 0 < v.bound D β z :=
    let ⟨_, p, l⟩ := C.zone; let ⟨_, q, k⟩ := Grids.above_bound (A := A) (v := v) (β := β) poles p; q.trans_le (k z (l A m))
  have f : Scene.IsFine (Φ.pair sw) S (Z N) H A (·.base) (v.bound D β) I.inner X d e := ⟨pos, left, fun j z m => above_mono y₀ ((fine j).2 z m).1, fun j z m =>
    let ⟨i, l⟩ := (fine j).2 z m
    ⟨r₂ z i.1 _ (apart_rev l), fun η g => ⟨by rw [Grids.bound_smul v (b.1.tame.log_ne i.1), bound j z m, bound j _ (X.point_mem j).2], r₁ η g _ _ l⟩⟩⟩
  obtain ⟨s, rows, h, fixes, ports⟩ := Φ.exists_work sw covers o wd.2 pΨ C.1 fx fits₁ e₁ ⟨pθ.le, by linarith⟩ (P.leaves.isCompact_core.smul x.1).measurableSet
    (patch I _ _ Φ.centre) (fin.eventually_all.2 fun η _ => eventually_all.2 fun j => (fixed_core (X := X) pos j t).smul (L.toSL η))
    ((fin.image2 (fun η j => L.toSL η • (X.point j).2) finite_univ).insert x.2)
  have grow : Monotone fun i : ℕ => U * (U⁻¹ * U) ^ i := fun _ _ l => mul_subset_mul_left (Set.pow_subset_pow_right ⟨1, by simpa, 1, u₁, mul_one 1⟩ l)
  replace win := (smul_set_mono (chain.trans P.leaves.step_subset)).trans win
  refine (Φ.low_core sw covers o wd.2 pΨ ((h.iterate (Y := Z) (Z := fun i => x.1 • (U * (U⁻¹ * U) ^ i)) R f fin
    (fun η g j => ⟨fixes η g j, ports _ (.inr ⟨η, g, j, trivial, rfl⟩)⟩) (fun _ => (u.mul_right.smul x.1).measurableSet) (fun _ _ l => smul_set_mono (grow l)) win
    (by simpa using ⟨1, u₁⟩) (fun _ l => mono l) (by linarith) t₁.le ⟨mul_nonneg (Finset.sum_nonneg fun k _ => (pos k).le) (by positivity), loss⟩ (by linarith) lc
    ((div_le_iff₀ (half_pos pc)).1 many) (fun i l => ⟨_, inner _ (cl i), zs i ▸ wi i l, _, e₃ i l, gain i l⟩) fun i l η j ⟨a, a₁, a₂⟩ b => ?_).mono (by simp) .rfl le_rfl le_rfl)
    (ports _ (.inl rfl) (above_mono y₀ i)).some (u.smul x.1).measurableSet (by linarith) (by linarith) (by linarith) (fun z m => w₀.mem i.1 (m.1.trans wd.2)) le cell
    sites).of_le .rfl .rfl
  have g := (closed η ⟨⟨a, win (smul_set_mono (grow l.le) a₁), smul_set_mono (X.leaves_subset j) a₂⟩,
    b.mono (inter_subset_inter_right _ (smul_set_mono fun z m => y₀ ((fine j).2 z m).1.1))⟩ 1 (by simp)).1
  have this : L.toG η • (X.point j).1 • U ⊆ x.1 • (U * (U⁻¹ * U) ^ (i + 1)) := by
    rw [pow_succ, ← mul_assoc, smul_smul]; exact smul_subset_of_meets a₁ (smul_smul (L.toG η) _ U ▸ smul_set_mono (fine j).1 a₂)
  obtain ⟨win, _, _, cell, low⟩ := list j
  refine ⟨g, (smul_set_mono (fine j).1).trans this, Φ.splits sw covers o wd.2 pΨ R f fits one g win
    ((smul_set_mono (subset_mul_left _ P.leaves.one_mem_step)).trans ((P.leaves.smul_mid ?_).trans (mul_smul ..).le)) cell low⟩
  simpa [mem_smul_set_iff_inv_smul_mem] using smul_set_mono ((grow l).trans chain) (this (smul_mem_smul_set (smul_mem_smul_set u₁)))

end SteinbergForms.Filling.Cells
