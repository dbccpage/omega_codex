import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.VertexAvoidsWalls
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.HarnackInequality

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set Matrix
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {m : ℕ} {M : Axes m} {B U V Y Z : Set (Pt (m + 1))} {ε : ℝ≥0} {j : Option (Fin 2 × Fin m)} {s : Finset (Fin (m + 1) → Curve)} {x : Pt (m + 1)}

structure Loose {S : Type} (l : Filter S) (e : S → Cl) : Prop where
  one : ∀ᶠ z in l, ‖e z‖₊ = 1
  le (P : Polynomial Cl) (j) : ∀ᶠ z in l, ‖P.coeff j‖₊ ≤ ‖P.eval (e z)‖₊

theorem Loose.of_moves {S : Type} {l : Filter S} {e : S → Cl} (h : Moves l e) : Loose l e := ⟨h.eventually_norm (), moves_eval h⟩

theorem Loose.inv {S : Type} {l : Filter S} {e} (h : Loose l e) : Loose l e⁻¹ := ⟨by simpa using h.one, fun P j => by
  filter_upwards [h.one, h.le P.reverse (Polynomial.revAt P.natDegree j)] with z o l
  have := invertibleOfNonzero (inv_ne_zero (Rigid.ne_of_le one_pos o.ge))
  rw [Pi.inv_apply, Polynomial.eval, ← Polynomial.eval₂_reverse_mul_pow]; simpa [o, Polynomial.coeff_reverse] using l⟩

variable (M j ε s U Y) in
structure Slide : Prop where
  inv (γ : SL(m + 1, ℚ_[ℓ])) : ∀ z ∈ U, γ • z ∈ U ∧ (z ∈ Y → γ • z ∈ Y)
  out : ∀ x ∈ U, ∃ η > 0, ∃ up down : Set (Pt (m + 1) → Cl), (up ∪ down).Finite ∧ (∀ V, Plain M V → ∀ e ∈ up ∪ down, HasAnalyticLeadingTerm V e) ∧
    (∀ z, Along M x z ε j s → (none ≠ j → ‖z.base - x.base‖₊ ≤ η) → (z ∈ U ↔ (∀ e ∈ up, ‖e z‖₊ ≤ 1) ∧ ∀ e ∈ down, 1 ≤ ‖e z‖₊)) ∧
    ∀ l : Filter _, (∀ᶠ z in l, z ∈ U ∧ Along M x z ε j s ∧ (none ≠ j → ‖z.base - x.base‖₊ ≤ η)) → ∀ e ∈ up ∪ down, Loose l e → Y ∈ l

theorem Edge.all_ge {T 𝓔 : Set _} (h : Edge B V T) (f : 𝓔.Finite) (k : ∀ e ∈ 𝓔, HasAnalyticLeadingTerm V e) :
    Edge B {z ∈ V | ∀ e ∈ 𝓔, 1 ≤ ‖e z‖₊} (T ∪ 𝓔⁻¹) := by
  induction 𝓔, f using Finite.induction_on with
  | empty => simpa
  | insert _ _ i => convert (i fun e m => k e (.inr m)).ge ((k _ (.inl rfl)).subset (sep_subset ..)) using 1; exacts [by grind, by simp]

theorem Slide.restrict (h : Slide M U Y ε j s) (hx : x ∈ U) (d : ℚ × ℚ) : ∃ W 𝓔, x ∈ W ∧ W ⊆ U ∧ (∀ γ : SL(m + 1, ℚ_[ℓ]), ∀ z ∈ W, γ • z ∈ W) ∧
    (∀ V, Plain M V → (∀ z ∈ V, Along M x z ε j s) → Cuts W V 𝓔) ∧ ∀ (𝒰 : Ultrafilter _) a (t : Option (Fin 2 × Fin m) → _) (u : Fin (2 * (m + 1) - 1) → _),
      (none ≠ j → t none = coords M d x.base a none) → (∀ i, u i ∈ range t ∪ 𝓔) → Free 𝒰.1 u → (∀ᶠ z in 𝒰, z ∈ W ∧ z ∉ Y ∧ Along M x z ε j s) →
        Free 𝒰.1 (fun i => t (some i)) ∧ (none = j → Free 𝒰.1 t) := by
  obtain ⟨η, p, up, down, f, leg, cut, stop⟩ := h.out x hx
  obtain ⟨q, -, l⟩ := exists_btwn (lt_min p (negPower_pos d.2))
  rw [lt_min_iff] at l
  obtain ⟨e, an, size⟩ : ∃ e, (∀ V, Plain M V → HasAnalyticLeadingTerm V e) ∧ ∀ z, ‖e z‖₊ ≤ 1 ↔ ‖z.base - x.base‖₊ ≤ pw q :=
    ⟨coords M (0, q) x.base 0 none, fun _ p => p.hasAnalyticLeadingTerm₂ _, fun _ => coords_none⟩
  refine ⟨{z ∈ U | none ≠ j → ‖z.base - x.base‖₊ ≤ pw q}, {f | f = e ∧ none ≠ j} ∪ (up ∪ down⁻¹), ⟨hx, by simp⟩, sep_subset .., fun γ z m => ⟨(h.inv γ z m.1).1, by simpa using m.2⟩,
    fun V p a S T W w edge => ?_, fun 𝒰 a t u base mem free H => ?_⟩
  · replace p := p.subset w
    have := ((edge.all (U := {f | f = e ∧ none ≠ j}) ((finite_singleton e).subset fun _ => And.left) fun f m => m.1 ▸ an _ p).all (f.subset subset_union_left)
      fun f m => leg _ (p.subset (sep_subset ..)) f (.inl m)).all_ge (f.subset subset_union_right) fun f m => leg _ (p.subset fun _ m => m.1.1) f (.inr m)
    simp only [union_assoc] at this
    refine (congrArg (Edge S · _) (Set.ext fun z => ?_)).mpr this
    simp only [mem_inter_iff, mem_ofPred, and_imp, forall_eq, size, and_assoc]
    exact and_congr_right fun m => and_comm.trans (and_congr_right fun k => cut z (a z (w m)) fun o => (k o).trans l.1.le)
  replace mem (i) : u i ∈ range t ∨ u i = e ∧ none ≠ j := (mem i).imp_right fun m => m.resolve_right fun m => by
    have S := stop 𝒰 (H.mono fun z h => ⟨h.1.1, h.2.2, fun o => (h.1.2 o).trans l.1.le⟩)
    have L := Loose.of_moves (free_moves free i)
    obtain ⟨z, h, y⟩ := (H.and (show Y ∈ 𝒰.1 from Or.elim m (fun m => S (u i) (.inl m) L) fun m => S (u i)⁻¹ (.inr (mem_inv.1 m)) L.inv)).exists
    exact h.2.1 y
  by_cases o : none = j
  · have := free_of_range free (fun i => (mem i).resolve_right (·.2 o)) (by simp; omega)
    exact ⟨free_comp this (Option.some_injective _), fun _ => this⟩
  suffices Free 𝒰.1 fun i : Option (Fin 2 × Fin m) => i.elim e fun i => t (some i) from ⟨(free_comp this (Option.some_injective _) :), fun k => (o k).elim⟩
  refine free_of_range free (fun i => ?_) (by simp; omega)
  obtain ⟨_ | k, m⟩ | m := mem i
  · obtain ⟨z, h, one⟩ := (H.and (free.eventually_norm i)).exists
    rw [← m, base o, nn_coords] at one
    exact absurd (eq_of_div_eq_one one) ((h.1.2 o).trans_lt l.2).ne
  exacts [⟨some k, m⟩, ⟨none, m.1.symm⟩]

theorem start {P 𝓔 σ E C} {a : _ → Curve} {d : ℚ × ℚ} (split : Splits B P {z | ‖z.base - x.base‖₊ ≤ pw d.1 ∧ ∀ j, ‖gap M j (a j) z‖₊ ≤ pw d.1}) (l : pw d.2 ≤ pw d.1) (hx : x ∈ B ∩ U)
    (c : Centred M x (pw d.1) C a) (h : ∀ V, P V → Plain M V ∧ V ⊆ Z ∧ Cuts U {z ∈ V | ∀ j, ‖coords M d x.base a j z‖₊ ≤ 1} 𝓔) (sub : IsSub (Z ∩ U) σ E) :
    ∃ (𝒰 : Ultrafilter _) (u : Fin (2 * (m + 1) - 1) → _), (∀ i, u i ∈ range (coords M d x.base a) ∪ 𝓔) ∧ Free 𝒰.1 u ∧
      ∀ᶠ z in 𝒰, z ∈ Z ∩ U ∧ (∀ j, ‖coords M d x.base a j z‖₊ ≤ 1) ∧ σ x - E ≤ σ z := by
  obtain ⟨t, -, cover, split⟩ := split
  obtain ⟨V, i, v⟩ := cover hx.1
  obtain ⟨plain, z, cut⟩ := h V (split V i).1
  obtain ⟨𝒰, u, m, f, h⟩ := sub.peaks _ (inter_subset_inter_left _ ((sep_subset ..).trans z)) _ ((cut _ _ _ .rfl (plain.edge (split V i).2 d x.base a)).subset
    fun z m => (coords_le.1 m.1.1.2).imp_left l.trans') _ (.const 0) x ⟨⟨v, coords_le.2 ⟨by simp, fun j => (c j).2.2⟩⟩, hx.2⟩
  exact ⟨𝒰, u, by rwa [empty_union] at m, f, h.mono fun _ h => ⟨⟨z h.1.1.1, h.1.2⟩, h.1.1.2, by simpa using h.2⟩⟩

theorem radii_along (b : Bounded B) (A : Affine M B) (C j s) (e : 0 < ε) :
    ∀ᶠ d in radii, ∀ x ∈ B, ∀ a, Centred M x (pw d.1) C a → ∀ z ∈ B, (∀ i ≠ j, ‖coords M d x.base a i z‖₊ ≤ 1) → Along M x z ε j s :=
  ((radii_first (eventually_along b A C j s e)).and radii_le).mono fun _ h x u a c z v k =>
    h.1 x u z v a c (fun o => (coords_none.1 (k _ o)).trans h.2) fun _ o => coords_some.1 (k _ o)

theorem dom_cocompact (b : Bounded B) (A : Affine M B) (j s) (e : 0 < ε) : Dom fun U Y => Slide M U Y ε j s ∧ ∀ z ∈ U, ∃ γ : SL(m + 1, ℚ_[ℓ]), γ • z ∈ B := by
  obtain ⟨Z, hZ, b', A'⟩ := A.around b
  have sub := subset_of_around hZ
  obtain ⟨T, f, cover, -, small⟩ := exists_cover b ((fine_plain b A).and (fine_subset hZ))
  have plain {V} : (∃ W ∈ T, V ⊆ W) → Plain M V ∧ V ⊆ Z := fun ⟨W, m, l⟩ => ⟨(cover W m).2.1.subset l, l.trans (cover W m).2.2⟩
  obtain ⟨C, centre⟩ := exists_centred b A
  have sys : ∀ᶠ d in radii, ∀ N, ∃ (α : Type) (f : α → _) (i : _) (𝒮 : _), f i = j ∧ (∀ᶠ S in genericPieceFilter f 𝒮, Splits B (∃ W ∈ T, · ⊆ W) S) ∧
      (∀ x ∈ B, ∀ a, (∀ j, a j ∈ sums N C) → ∀ c, ‖c‖₊ ≤ 1 → scaled j c (coords M d x.base a) ∈ 𝒮) ∧
      ∀ {l} (t : _ → Pt (m + 1) → Cl), Free l (fun i => t (some i)) ∧ (none = j → Free l t) → Free l fun i => t (f i) := by
    obtain _ | i := j
    · refine .of_forall fun d N => ⟨_, _, none, _, rfl, pieces_splits (𝒯 := multiples (system N C M B d)) b card_coords ((fine_plain b A).mono fun V p => ?_) small,
        fun x m a s c l i => ⟨_, by split <;> simp [l], _, ⟨x, m, a, s, i, rfl⟩, rfl⟩, fun _ h => h.2 rfl⟩
      exact ((p.spanned b).and self_mem_nhdsWithin).exists.imp fun _ h => ⟨h.2, h.1.multiples⟩
    have := splits (L := radii.comap (Prod.fst (β := ℕ))) (fun _ _ g _ p => ((eventually_sparse b' A' g p C).comap _).mono fun d h => h d.2) b hZ small
    exact (eventually_comap.1 (eventually_bind.1 this)).mono fun d h N => ⟨_, _, i, _, rfl, h (d, N) rfl,
      fun x m a s c l => ⟨x, sub m, a, s, fun k => if k = some i then c else 1, rfl, fun _ => by dsimp only; split <;> simp [l], rfl⟩, fun _ => And.left⟩
  obtain ⟨d, sys, le, split, along⟩ := (sys.and (radii_le.and ((radii_first (eventually_splits b A C small)).and (radii_along b' A' C j s e)))).exists
  obtain ⟨N, centre⟩ := centre _ (negPower_pos d.1)
  obtain ⟨α, φ, i, 𝒮, rfl, gen, sys, free⟩ := sys N
  obtain ⟨κ, span, one⟩ := ((f.eventually_all.2 fun V m => (cover V m).2.1.spanned (N := N) (C := C) (d := d) b).and self_mem_nhdsWithin).exists
  obtain ⟨D, pos, walk⟩ := walk i b small one (fun V ⟨W, m, l⟩ => (span W m).subset l le_rfl) gen
  refine fun K _ => ⟨Z, b', D + 1, by linarith, fun U Y ⟨slide, co⟩ σ E L h low z m => ?_⟩
  have E₀ := h.pos
  have top (z) (m : z ∈ U) : σ z ≤ sSup (σ '' (B ∩ U)) := let ⟨γ, k⟩ := co z m; le_csSup (h.bdd.mono (by gcongr)) ⟨_, ⟨k, (slide.inv γ z m).1⟩, h.inv ..⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, near⟩ := exists_lt_of_lt_csSup (s := σ '' (B ∩ U)) (let ⟨γ, k⟩ := co z m.2; ⟨_, _, ⟨k, (slide.inv γ z m.2).1⟩, rfl⟩) (sub_lt_self _ E₀)
  generalize sSup (σ '' (B ∩ U)) = S at top near
  refine (top z m.2).trans (le_of_not_gt fun no => ?_)
  obtain ⟨a, c, sums⟩ := centre x hx.1
  obtain ⟨W, 𝓔, w, l, inv, cut, stop⟩ := slide.restrict hx.2 d
  specialize along x (sub hx.1) a c
  have high {z} (m : z ∈ W) (k : ∀ j ≠ φ i, ‖coords M d x.base a j z‖₊ ≤ 1) (o : S - σ z ≤ (D + 1) * E) : z ∈ W ∧ z ∉ Y ∧ Along M x z ε (φ i) s := by
    obtain ⟨γ, u⟩ := co z (l m)
    obtain ⟨a, b, c, d⟩ := along _ (sub u) (by simpa only [coords_smul])
    exact ⟨m, fun y => by linarith [low _ ⟨sub u, l (inv γ z m)⟩ ((slide.inv γ z (l m)).2 y), h.inv γ z], by simpa using a, by simpa only [Shtuka.form_sl_smul] using b,
      by simpa only [gap_smul] using c, by simpa only [Shtuka.form_sl_smul] using d⟩
  obtain ⟨𝒰, u, mem, F, H⟩ := start (split x hx.1 a c) le ⟨hx.1, w⟩ c (fun V p => ⟨(plain p).1, (plain p).2,
    cut _ ((plain p).1.subset (sep_subset ..)) fun z m => along z ((plain p).2 m.1) fun j _ => m.2 j⟩) (h.subset (inter_subset_inter_right _ l))
  refine walk (U := W) (t := coords M d x.base a) E₀ (fun z m => top z (l m))
    (fun _ _ _ _ => .of_forall fun z m => let ⟨γ, k⟩ := co z (l m); ⟨_, ⟨k, inv γ z m⟩, h.inv .., coords_smul γ⟩)
    (fun j => ⟨x, hx.1, a, sums, j, rfl⟩) (sys x hx.1 a sums) (fun V p => ⟨cut _ ((plain p).1.subset (sep_subset ..)) fun z m => along z ((plain p).2 m.1) m.2,
      (h.subset (inter_subset_inter (plain p).2 l)).peaks⟩)
    (fun c 𝒰 u _ m F H => free _ (stop 𝒰 a _ u (fun o => by ext; simp [scaled, o]) m F (H.mono fun z h => high h.1 h.2.1 (by linarith [h.2.2])))) 𝒰
    (free _ (stop 𝒰 a _ u (fun _ => rfl) mem F (H.mono fun z h => high h.1.2 (fun j _ => h.2.1 j) (by nlinarith [h.2.2])))) (H.mono fun z h => ⟨h.1.2, h.2.1, by linarith [h.2.2]⟩)

theorem Along.mono {z δ t} (h : Along M x z δ j t) (l : δ ≤ ε) (k : s ⊆ t) : Along M x z ε j s := ⟨h.off, h.ne, fun i o => (h.akin i o).trans_le (max_le_max_right _ l),
  fun i o f m e => by simpa only [← max_assoc, max_eq_left l] using congr(max ε $(h.same i o f (k m) e))⟩

theorem dom_line (h : Steady Z) (A : Affine M Z) (j s) (e : 0 < ε) : Dom fun U Y => U ⊆ Z ∧ Slide M U Y ε j s := fun K b => by
  classical
  obtain ⟨k, k₀, k₁⟩ : ∃ k : Fin 2, (j = none → k = 0) ∧ ∀ i, some (k, i) ≠ j := by obtain _ | ⟨k, i⟩ := j; exacts [⟨0, by simp⟩, ⟨k + 1, by simp⟩]
  replace b := b.subset (inter_subset_left (t := Z))
  have A₁ := A.subset (inter_subset_right (s := K))
  obtain ⟨V, v, b', A'⟩ := A₁.around b
  obtain ⟨C, centre⟩ := exists_centred b A₁
  obtain ⟨d, H, one⟩ := ((eventually_curry_iff.1 (radii_le.and ((radii_first (eventually_splits b A₁ C ((fine_plain b A₁).and (fine_subset v)))).and
    (radii_along b' A' C j s e)))).and (tendsto_powNeg_atTop_zero.eventually_le_const one_pos)).exists
  obtain ⟨δ, p, clear⟩ := eventually_clear M b' C k d
  obtain ⟨c, q, lo⟩ := A k
  obtain ⟨net, unit, B, sub, bdd, co⟩ := exists_net h (mul_pos p q)
  obtain ⟨d', ⟨le, split, along⟩, clear⟩ := (H.and (tendsto_powNeg_atTop_zero.eventually (net.eventually_all.2 fun l m => clear l (unit l m)))).exists
  obtain ⟨η, r, small⟩ := exists_between (lt_min e p)
  rw [lt_min_iff] at small
  obtain ⟨X, bX, D, pos, dom⟩ := dom_cocompact bdd (A.subset sub) j (s ∪ net.image (algebraMap ℚ_[ℓ] _ ∘ ·)) r V b'
  refine ⟨_, b'.union bX, D + 1, by linarith, fun U Y ⟨u, slide⟩ σ E L h low x m => le_of_not_gt fun no => ?_⟩
  have hx : x ∈ K ∩ Z := ⟨m.1, u m.2⟩
  obtain ⟨_, centre⟩ := centre _ (negPower_pos d)
  obtain ⟨a, c, -⟩ := centre x hx
  obtain ⟨W, 𝓔, w, l, -, cut, stop⟩ := slide.restrict m.2 (d, d')
  specialize along x (subset_of_around v hx) a c
  obtain ⟨𝒰, t, mem, F, H⟩ := start (Z := V) (split x hx a c) le ⟨hx, w⟩ c (fun V p => ⟨p.1, p.2, cut _ (p.1.subset (sep_subset ..)) fun z m => along z (p.2 m.1) fun j _ => m.2 j⟩)
    (h.subset (inter_subset_inter subset_union_left l))
  replace F := (stop 𝒰 a _ t (fun _ => rfl) mem F (H.mono fun z k => ⟨k.1.2,
    fun y => by linarith [low z ⟨.inl k.1.1, l k.1.2⟩ y, k.2.2, mul_nonneg pos h.pos.le], along z k.1.1 fun j _ => k.2.1 j⟩)).1
  obtain ⟨z, ⟨m, o, high⟩, far⟩ := (H.and (net.eventually_all.2 fun l m => clear l m x (subset_of_around v hx) ⟨a, fun j => (c j).1⟩ 𝒰 1
    (by simpa using one) (by simpa only [one_mul] using! F))).exists
  suffices σ z ≤ L + D * E by linarith
  refine dom {z ∈ U | ∀ l ∈ net, δ ≤ ‖z.form k (algebraMap ℚ_[ℓ] _ ∘ l) / z.form k (M k 0)‖₊} Y ⟨⟨fun γ z m => ⟨⟨(slide.inv γ z m.1).1, by simpa using m.2⟩,
    (slide.inv γ z m.1).2⟩, fun x m => ?_⟩, fun z m => co z (u m.1) k fun l i => ?_⟩ σ E L (h.subset (inter_subset_inter subset_union_right (sep_subset ..)))
      (fun z m => low z ⟨.inr m.1, m.2.1⟩) z ⟨m.1, l m.2, fun l i => far l i (b'.log_ne m.1) (A'.ne m.1 k) (coords_le.1 o).1⟩
  · obtain ⟨r, p, up, down, f, leg, cut, stop⟩ := slide.out x m.1
    refine ⟨r, p, up, down, f, leg, fun z a n => (and_iff_left fun l i => ?_).trans (cut z (a.mono small.1.le (by simp)) n),
      fun l h => stop l (h.mono fun z h => ⟨h.1.1, h.2.1.mono small.1.le (by simp), h.2.2⟩)⟩
    exact (le_max_iff.1 ((le_max_of_le_right (m.2 l i)).trans (a.same k k₀ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ i))
      fun i e => (k₁ i e).elim).le)).resolve_left small.2.not_ge
  · grw [Shtuka.wall_eq (‹Steady Z›.log_ne (u m.1)), m.2 l i, lo z (u m.1), ← nnnorm_mul, div_mul_cancel₀ _ (A.ne (u m.1) k)]

end SteinbergForms.Leaf.Potential
