import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Scale

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Slow
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Image Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal
open Gens (all)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {K : Space₂ S.sec} {A U : Set (Label n)} {θ η ρ κ ε : ℝ} {D E : ℝ × ℝ} {f g : S.R}
  {ι : Type} [Fintype ι] {𝔞 𝔟 : Gens S.R}

variable (S) in
def deep (A : Set (Label n)) (θ : ℝ) : Gens S.R := {p | p.2 ∈ S.eqns A θ p.1}

theorem ideal_single (N : Space₂ S.sec) (X D) : N.ideal X {(E, f)} D = (X (D - E)).map (DistribSMul.toLinearMap N.Λ N.Amb f) := iSup_singleton

theorem ideal_one (N : Space₂ S.sec) (X D) : N.ideal X {(0, 1)} D = X D := by ext; simp [ideal_single]

theorem excess_add (N : Space₂ S.sec) (a : 𝔞 ⊆ all S.sec) (𝔟 D) : N.excess 𝔞 𝔟 D + N.excess {(0, 1)} (𝔞 ∪ 𝔟) D = N.excess {(0, 1)} 𝔟 D := by
  simp only [Space₂.excess, ideal_one, N.ideal_union]; rw [← N.G.sup_left, sup_eq_right.2 (N.isSub_Γ.ideal_le a)]

theorem excess_ne_top (N : Space₂ S.sec) (a : 𝔞 ⊆ all S.sec) (𝔟 D) : N.excess 𝔞 𝔟 D ≠ ∞ := N.len_ne_top (N.isSub_Γ.ideal_le a)

theorem excess_left (N : Space₂ S.sec) {E'} (h : ∀ p ∈ 𝔞, (E' + p.1, g * p.2) ∈ 𝔟) (D) : N.excess {(E' + E, g * f)} 𝔟 (E' + D) ≤ N.excess {(E, f)} 𝔞 D := by
  refine le_trans (N.G.mono ?_ (Submodule.map_le_iff_le_comap.2 (N.ideal_le_iff.2 fun p m ξ x => ?_))) (N.G.map_le (DistribSMul.toLinearMap N.Λ N.Amb g) ..)
  · rw [ideal_single, ideal_single, add_sub_add_left_eq_sub]; rintro _ ⟨ξ, m, rfl⟩; exact ⟨_, ⟨ξ, m, rfl⟩, (mul_smul ..).symm⟩
  · simpa [mul_smul] using N.smul_mem_ideal (X := N.Γ) (D := E' + D) (ξ := ξ) (h p m) (by simpa)

theorem excess_sum (N : Space₂ S.sec) (f : ι → S.R) (D) : N.excess {(E, ∑ i, f i)} 𝔟 D ≤ ∑ i, N.excess {(E, f i)} 𝔟 D := by
  refine le_trans (N.G.mono_left ?_) (N.G.iSup_le_sum ..)
  simp only [ideal_single]; rintro _ ⟨ξ, m, rfl⟩
  exact Set.mem_of_eq_of_mem Finset.sum_smul (Submodule.sum_mem_iSup fun i => ⟨ξ, m, rfl⟩)

theorem excess_congr (N : Space₂ S.sec) (m : (E, f - g) ∈ 𝔟) (D) : N.excess {(E, f)} 𝔟 D ≤ N.excess {(E, g)} 𝔟 D := by
  have z : N.excess {(E, f - g)} 𝔟 D = 0 := N.G.eq_zero (N.ideal_mono (Set.singleton_subset_iff.2 m))
  simpa [z] using excess_sum (E := E) (𝔟 := 𝔟) N ![f - g, g] D

theorem excess_move (swaps : S.HasSwaps) (N : Space₂ S.sec) (J D) : N.excess {(E, f)} (deep S A θ) D ≤ N.excess {(E, move J f)} (deep S A θ) D := by
  obtain ⟨γ, e⟩ := exists_move_eq J f
  obtain ⟨v, b, u, a, one, k⟩ := swaps γ⁻¹ {move J f}
  have := excess_left N (𝔞 := deep S A θ) (𝔟 := deep S A θ) (E := E) (f := move J f) (fun p m => ⟨S.mul_mem b m.1, m.2.mul_left (S.poly_mem b)⟩) D
  rw [zero_add, zero_add] at this
  refine le_trans (N.G.mono_left ?_) this
  rw [ideal_single, ideal_single]; rintro _ ⟨ξ, m, rfl⟩
  exact ⟨u • ξ, by simpa using N.smul_mem a m, by rw [k _ (Finset.mem_singleton_self _)]; simp [smul_smul, mul_assoc, e, one]⟩

theorem rank_le_sum {U : ι → Set (Label n)} {σ χ} {r : ι → ℝ} (p : S.IsPartition A U E σ χ) (h : S.IsSharp K A ρ κ) (k : ∀ i, S.IsSharp K (U i) (r i) κ) : ρ ≤ ∑ i, r i := by
  obtain ⟨T, ⟨a, b⟩, c⟩ := (((tendsto_atTop_add_const_left _ E tendsto_id).eventually (h.rank.and (absorb (𝔞 := {(0, 1)}) (D := 0) (h.onto p.denom)
    (Set.singleton_subset_iff.2 S.one_mem) (by simp) subset_rfl))).and (eventually_all.2 (k · |>.rank))).exists
  rw [a, Gens.one_mul, ← p.sum] at b
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => (k i).1), ENNReal.ofReal_sum_of_nonneg fun i _ => (k i).1]
  refine b.trans ((excess_sum ..).trans (Finset.sum_le_sum fun i _ => ?_))
  simpa [c] using excess_left K (𝔞 := S.rels (U i)) (𝔟 := S.rels A) (E := 0) (f := 1) (fun q m => ⟨S.mul_mem (p.mem i).1 m.1,
    (((p.mem i).2.mul_right (S.poly_mem m.1)).union (m.2.mul_left (S.poly_mem (p.mem i).1))).subset (by simp)⟩) T

theorem exists_glue (thin : S.HasThinLayers K A) (p : 0 < ε) : ∃ η > 0, ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {U V : ι → Set (Label n)} {r : ι → ℝ} {E : ι → ℝ × ℝ} {f : ι → S.R},
    (Pairwise fun i j => Disjoint (V i) (V j)) → (∀ i, U i ⊆ A ∩ V i ∧ S.Separated 1 (U i) (A \ V i) ∧ S.IsSharp K (U i) (r i) κ) → (∀ i, f i ∈ S.sec (E i) ∧ S.Nearly (V i) 1 η (f i)) →
    ∀ᶠ T in atTop, ∑ i, K.excess {(E i, od (f i))} (S.rels (U i)) T ≤ .ofReal ε := by
  obtain ⟨D₀, -, thin⟩ := thin ε p
  obtain ⟨η, pη, thin⟩ := thin 1
  refine ⟨η, pη, fun {ι _ _ U V r E f} disj h near => ?_⟩
  obtain ⟨F, σ, denom, cut⟩ := exists_cutoffs (h · |>.2.1)
  choose χ mχ on off using cut
  obtain ⟨E₀, le⟩ := Finite.exists_le E
  have pad (i) := IsDenom.theta (S := S) (sub_nonneg.2 (le i))
  let g (i) := f i * S.theta (E₀ - E i)
  have mg (i) : g i ∈ S.sec E₀ := by simpa using S.mul_mem (near i).1 (pad i).1
  let b := ∑ i, g i * χ i
  have mb : b ∈ S.sec (E₀ + F) := sum_mem fun i _ => S.mul_mem (mg i) (mχ i)
  have other {i j} (ne : j ≠ i) : S.Nearly (A ∩ V i) 1 0 (χ j) := (off j).subset fun _ m => ⟨m.1, (disj ne).notMem_of_mem_right m.2⟩
  have one (i) : S.Nearly (A ∩ V i) 1 0 (b - g i * χ i) := by
    rw [← Finset.sum_erase_eq_sub (f := fun i => g i * χ i) (Finset.mem_univ i)]; exact nearly_sum fun j m => (other (Finset.ne_of_mem_erase m)).mul_left (S.poly_mem (mg j))
  have nb : S.Nearly A 1 η b := ((nearly_iUnion (U := (A ∩ V ·)) fun i => by
    simpa [g] using (one i).add ((((near i).2.subset Set.inter_subset_right).mul_right (S.poly_mem (pad i).1)).mul_right (S.poly_mem (mχ i)))).union ((nearly_sum (A := A \ ⋃ i, V i) fun i _ =>
      ((off i).subset (Set.sdiff_subset_sdiff_right (Set.subset_iUnion V i))).mul_left (S.poly_mem (mg i))).mono le_rfl pη.le)).subset (by simp [← Set.inter_iUnion])
  have my (i) : od (b * χ i) ∈ S.sec (E₀ + F + F) := move_mem' _ (S.mul_mem mb (mχ i))
  filter_upwards [thin 1 one_pos 0 le_rfl (by simp) _ (fun _ => .range fun i => od (b * χ i)) fun _ => ⟨Set.range_subset_iff.2 my, Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩, od b,
      S.poly_mem (move_mem' _ mb), nb.move _, Set.forall_mem_range.2 fun i => ⟨od (χ i), S.poly_mem (move_mem' _ (mχ i)), by rw [map_mul, sub_self]; exact nearly_zero⟩⟩,
    eventually_all.2 fun i => absorb (𝔞 := {(E i, od (f i))}) (D := E i) ((h i).2.2.onto ((((pad i).mul denom).mul denom).move odd))
      (Set.singleton_subset_iff.2 (move_mem' _ (near i).1)) (by simp) subset_rfl] with T thin onto
  refine le_trans (Finset.sum_le_sum fun i _ => (onto i).trans ?_) ((K.sum_excess (fun i => {(E₀ + F + F, od (b * χ i))}) (S.rels A) T).trans_le
    (le_trans (K.excess_mono (Set.iUnion_subset fun i => Set.singleton_subset_iff.2 ?_) (Set.union_subset ?_ subset_rfl)) (thin.trans_eq (by rw [mul_one]))))
  · rw [show Gens.mul _ _ = {(E₀ + F + F, od (g i * σ * σ))} by simp [Gens.mul, g, ← add_assoc, mul_assoc, od, -moveHom_apply, ← moveHom_apply]]
    refine (excess_congr K (𝔟 := S.rels (U i)) (g := od (b * χ i)) ⟨sub_mem (move_mem' _ (S.mul_mem (S.mul_mem (mg i) denom.1) denom.1)) (my i), ?_⟩ T).trans
      (K.excess_mono subset_rfl (Set.union_subset (Set.iUnion₂_subset fun j l => Set.singleton_subset_iff.2
        ⟨my j, (((other (ne_of_gt l)).subset (h i).1).mul_left (S.poly_mem mb)).move _⟩) (rels_mono ((h i).1.trans Set.inter_subset_left))))
    have := ((((on i).mul_left (S.poly_mem (mg i))).sub ((one i).subset (h i).1)).mul_right (S.poly_mem denom.1)).add ((on i).mul_left (S.poly_mem mb))
    rw [add_zero, add_zero, show (g i * (σ - χ i) - (b - g i * χ i)) * σ + b * (σ - χ i) = g i * σ * σ - b * χ i by generalize g i = u, b = v; noncomm_ring] at this
    exact map_sub od (g i * σ * σ) _ ▸ this.move odd
  · exact ⟨_, ⟨_, ⟨1, ⟨by simpa using S.one_mem, .of_poly (one_mem _)⟩, rfl⟩, rfl⟩, _, ⟨_, Set.mem_iUnion_of_mem 0 ⟨i, rfl⟩, rfl⟩, by simp⟩
  · rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩; exact ⟨move_mem' _ m.1, (m.2.move _).mono (by simp) le_rfl⟩

theorem exists_piece (compact : IsCompact A) (ne : A.Nonempty) (sep : ∀ B ⊆ A, ∀ B' ⊆ A, IsCompact B → IsCompact B' → Disjoint B B' → S.Separated 1 B B')
    (sharp : ∀ B ⊆ A, ∃ r, S.IsSharp K B r κ) (h : S.IsSharp K A ρ κ) (pρ : 0 < ρ) (thin : S.HasThinLayers K A) (p : 0 < ε) : ∃ η > 0, ∀ U : A → Set (Label n), (∀ x, U x ∈ 𝓝 x.1) →
    ∃ x B, ∃ r > 0, S.IsSharp K B r κ ∧ ∀ E, ∀ f ∈ S.sec E, S.Nearly (U x) 1 η f → ∃ᶠ T in atTop, K.excess {(E, od f)} (S.rels B) T < .ofReal (ε * r) := by
  obtain ⟨N, colours⟩ := hasColours compact ne
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt (mul_pos p pρ) N
  obtain ⟨η, pη, glue⟩ := exists_glue (κ := κ) thin pδ
  refine ⟨η, pη, fun U near => ?_⟩
  obtain ⟨I, V, colour, col, fine⟩ := colours U near
  choose x fine using fine
  obtain ⟨W, cW, sub, cover⟩ := compact.finite_compact_cover .univ V (fun i _ => col.isOpen i) (by simpa using col.cover)
  choose O o inner outer using fun i => (cW i).exists_isOpen_closure_subset ((col.isOpen i).mem_nhdsSet.2 (sub i))
  obtain ⟨_, -, _, _, part⟩ := exists_partition (S := S) (A := A) (U := (A ∩ O ·)) (W := W) (by simpa using cover.le) fun i => by
    rw [Set.sdiff_self_inter]
    exact sep _ (cover ▸ Set.subset_iUnion₂_of_subset i (by simp) subset_rfl) _ Set.sdiff_subset (cW i) (compact.diff (o i)) (Set.disjoint_sdiff_right.mono_left (inner i))
  choose r sharp using fun i => sharp (A ∩ closure (O i)) Set.inter_subset_left
  have total := rank_le_sum (U := fun i => A ∩ closure (O i)) ⟨part.1, fun i => ⟨(part.2 i).1, (part.2 i).2.subset (by gcongr; exact subset_closure)⟩, part.3⟩ h sharp
  by_contra! bad
  replace bad (i) : ∃ E, ∃ f ∈ S.sec E, S.Nearly (U (x i)) 1 η f ∧ ∀ᶠ T in atTop, .ofReal (ε * r i) ≤ K.excess {(E, od f)} (S.rels (A ∩ closure (O i))) T :=
    (sharp i).1.eq_or_lt.elim (fun e => ⟨0, 0, zero_mem _, nearly_zero.mono le_rfl pη.le, by simp [← e]⟩) (bad _ _ _ · (sharp i))
  choose E f mf nf bad using bad
  obtain ⟨T, bad, glue⟩ := ((eventually_all.2 bad).and (eventually_all.2 fun c => glue (ι := {i // colour i = c}) (V := (V ·)) (U := fun i => A ∩ closure (O i)) (r := (r ·)) (E := (E ·))
    (f := (f ·)) (fun i j ne => col.disjoint (i.2.trans j.2.symm) (Subtype.coe_ne_coe.2 ne)) (fun i => ⟨Set.inter_subset_inter_right _ (outer i), sep _ Set.inter_subset_left _ Set.sdiff_subset
      (compact.inter_right isClosed_closure) (compact.diff (col.isOpen i)) (Set.disjoint_sdiff_right.mono_left (Set.inter_subset_right.trans (outer i))), sharp i⟩)
    fun i => ⟨mf i, (nf i).subset (fine i)⟩)).exists
  have := (Finset.sum_le_sum (s := .univ) fun i _ => bad i).trans ((Fintype.sum_fiberwise colour _).ge.trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => glue c))
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg p.le (sharp i).1, ← ENNReal.ofReal_nsmul, ENNReal.ofReal_le_ofReal_iff (by positivity), ← Finset.mul_sum] at this
  simp at this; nlinarith

theorem exists_sharp (S : Square L n) (p : 0 < ε) : ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ {K A ρ}, S.IsSharp K A ρ κ → 0 < ρ → ∀ᶠ D : ℝ × ℝ in atTop,
    S.colength A D ≤ .ofReal ((1 + ε) * ρ * (D.1 + D.2) ^ S.d) ∧ ∀ 𝔟 ⊆ all S.sec, S.rels A ⊆ 𝔟 →
      ∀ᶠ T in atTop, .ofReal ((1 - ε) * (D.1 + D.2) ^ S.d) * K.excess {(0, 1)} 𝔟 T ≤ S.space₂.excess {(0, 1)} 𝔟 D := by
  obtain ⟨κ, lt, pκ, lo, hi⟩ := ((eventually_gt_nhds one_pos).and ((((tendsto_id (x := 𝓝 (1 : ℝ))).pow S.d).eventually_const_le (u := 1 - ε) (by simpa)).and
    (((tendsto_inv₀ one_ne_zero).pow (S.d + 1)).eventually_le_const (u := 1 + ε) (by simpa)))).exists_lt
  refine ⟨κ, ⟨pκ, lt⟩, fun {K A ρ} h pρ => ?_⟩
  obtain ⟨t, lower⟩ := h.lower
  obtain ⟨b, upper⟩ := eventually_atTop.1 (h.upper (ρ / κ) ((lt_div_iff₀ pκ).2 (by nlinarith)))
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (t, b), eventually_ge_atTop (0, κ * t / (1 - κ)), eventually_ge_atTop (0, t)]
    with ⟨x, y⟩ ⟨(px : 0 ≤ x), (py : 0 ≤ y)⟩ ⟨a, b⟩ ⟨_, c⟩ ⟨_, e⟩
  replace c := (div_le_iff₀ (sub_pos.2 lt)).1 c
  refine ⟨(upper y b x px).trans (ENNReal.ofReal_le_ofReal ?_), fun 𝔟 sub le => (lower (x - t) (sub_nonneg.2 a) y e {(0, 1)} (Set.singleton_subset_iff.2 S.one_mem) 𝔟 sub le (x, y)
    (by simp)).mono fun T => le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)⟩
  · grw [← hi, show y + x / κ ≤ (x + y) / κ by linarith [le_div_self py pκ lt.le, add_div x y κ]]; exact le_of_eq (by simp only [div_pow, inv_pow]; field_simp; ring)
  · grw [lo, ← mul_pow]; dsimp only [id] at c ⊢; gcongr; linarith

variable (S) in
structure IsThin (U A : Set (Label n)) (θ η ρ ε b : ℝ) : Prop where
  upper {D : ℝ × ℝ} : (b, b) ≤ D → S.space₂.excess {(0, 1)} (deep S A θ) D ≤ .ofReal ((1 + ε) * ρ * (D.1 + D.2) ^ S.d)
  lower {D E : ℝ × ℝ} {σ : S.R} : (b, b) ≤ D → S.IsDenom E σ → .ofReal ((1 - ε) * ρ * (D.1 + D.2) ^ S.d) ≤ S.space₂.excess {(E, σ)} (deep S A θ) (E + D)
  near {D E : ℝ × ℝ} {f : S.R} : (b, b) ≤ D → f ∈ S.sec E → S.Nearly U θ η f → S.space₂.excess {(E, f)} (deep S A θ) D ≤ .ofReal (3 * ε * ρ * (D.1 + D.2) ^ S.d)

theorem exists_thin (pure : S.IsPure) (swaps : S.HasSwaps) (p : ε ∈ Set.Ioo 0 1) : ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ {K U A ρ η}, S.IsSharp K A ρ κ → 0 < ρ →
    (∀ E, ∀ f ∈ S.sec E, S.Nearly U 1 η f → ∃ᶠ T in atTop, K.excess {(E, od f)} (S.rels A) T < .ofReal (ε * ρ)) → ∃ b > 0, IsThin S U A 1 η ρ ε b := by
  obtain ⟨p, lt⟩ := p
  refine (exists_sharp S p).imp fun κ ⟨m, sharp⟩ => ⟨m, fun {K U A ρ η} h pρ thin => ?_⟩
  obtain ⟨b, sharp⟩ := eventually_atTop.1 (sharp h pρ)
  have k {D : ℝ × ℝ} (l : (1 ⊔ b.1 ⊔ b.2, 1 ⊔ b.1 ⊔ b.2) ≤ D) := sharp D (le_trans (by constructor <;> simp) l)
  have pos {D : ℝ × ℝ} (l : (1 ⊔ b.1 ⊔ b.2, 1 ⊔ b.1 ⊔ b.2) ≤ D) : 0 ≤ (D.1 + D.2) ^ S.d := pow_nonneg (add_nonneg (le_trans (by simp) l.1) (le_trans (by simp) l.2)) _
  refine ⟨_, by simp, fun l => (k l).1, fun l d => ?_, fun {D E f} l m near => (excess_move swaps _ odd D).trans ?_⟩
  · obtain ⟨T, a, b⟩ := (((k l).2 _ rels_subset subset_rfl).and h.rank).exists
    rwa [b, ← ENNReal.ofReal_mul' pρ.le, mul_right_comm, ← colength, ← pure d] at a
  have mf : {(E, od f)} ⊆ all S.sec := Set.singleton_subset_iff.2 (move_mem' _ m)
  obtain ⟨T, a, b, c⟩ := ((thin E f m near).and_eventually (((k l).2 _ (Set.union_subset mf rels_subset) Set.subset_union_right).and h.rank)).exists
  have rest : .ofReal (ρ - ε * ρ) ≤ K.excess {(0, 1)} ({(E, od f)} ∪ S.rels A) T := by
    grw [ENNReal.ofReal_sub _ (by positivity), tsub_le_iff_left, ← c, ← a, excess_add K mf]
  have := pos l; have := sub_pos.2 lt
  grw [← rest, ← ENNReal.ofReal_mul (by positivity)] at b
  refine (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ((add_le_add le_rfl b).trans ((excess_add _ mf ..).trans_le (k l).1))).trans ?_
  rw [← ENNReal.ofReal_sub _ (by rw [← one_sub_mul]; positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith [show 0 ≤ ε * ε * ρ * (D.1 + D.2) ^ S.d by positivity])

end FormsAsCovers.Summit.Robustness.Slow
