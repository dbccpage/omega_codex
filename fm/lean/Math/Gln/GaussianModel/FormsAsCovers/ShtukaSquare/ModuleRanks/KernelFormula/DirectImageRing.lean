import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.DirectImages
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.DegreeExchange

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal
open Layer (deg gens)
open scoped ENNReal
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {R 𝔾 𝔎 ℒ : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] [Group 𝔎] [Preorder ℒ] [OrderBot ℒ]
  {S : Square L n} (𝓒 : Cells n 𝔎 ℒ) (Φ : ℚ × ℚ → ℚ × ℚ → S.R → R) (Y : Geometry R) {k t t₀ t₁ τ : ℚ} {C C₀ T : ℝ} {l : ℒ}

structure Holds (𝓢 : Graded (ℚ × ℚ) S.R) (k : ℚ) : Prop where
  part (l : ℒ) (Z : Finset (Fin (𝓒.index l))) : basis S (part 𝓒 l Z) ⊆ 𝓢.all
  power : power S k ∈ 𝓢.all
  pos : 0 ≤ k

abbrev Labelled (t : ℚ) := System (fun l c => rel Φ t (𝓒.coset l c)) Y.toSpace

variable {𝓒 Φ Y} {c : ℝ≥0∞} {𝓢 : Graded (ℚ × ℚ) S.R} {W : Labelled 𝓒 Φ Y t}

structure Glued (k : ℚ) (W : Labelled 𝓒 Φ Y t) : Prop where
  w : W.w = k
  B : W.B = rel Φ (t + k) (𝓒.set ⊥)
  θ : W.θ = mat Φ (t + k) (power S k)
  a (l : ℒ) (c i : Fin (𝓒.index l)) : W.a l c - (if c = i then mat Φ (t + k) (power S k) else 0) ∈ secs Y.toSpace (rel Φ (t + k) (𝓒.coset l i)) k

theorem Holds.coset (h : Holds 𝓒 𝓢 k) (i) : basis S (𝓒.coset l i) ⊆ 𝓢.all := part_single i ▸ h.part l {i}

theorem Holds.set (h : Holds 𝓒 𝓢 k) : basis S (𝓒.set ⊥) ⊆ 𝓢.all := part_univ (𝓒 := 𝓒) ⊥ ▸ h.part ⊥ _

variable (h : Push Φ Y c τ 𝓢) (holds : Holds 𝓒 𝓢 k)
include h holds

theorem Glued.len_le [Countable ℒ] (g : Glued k W) (le : t + k ≤ τ) (T : ℚ) : W.len T ≤ c * S.colength (𝓒.set ⊥) (t + k, k + T) :=
  (Y.G.mono_left (Y.ideal_le W.isGens.mem _)).trans (by simpa [g.w, g.B] using (h.coker holds.set le (k + T)).le)

theorem Glued.le_len (g : Glued k W) (le : t + k ≤ τ) (T : ℚ) : c * S.colength (𝓒.set ⊥) (t, T) ≤ W.len T := by
  have : W.θ ∈ secs Y.toSpace W.A W.w := by simpa using add_mem (ideal_sections_mono (J := W.A) Set.subset_union_right (W.sum ⊥)) (sum_mem (t := .univ) fun c _ => W.a_mem ⊥ c)
  refine le_trans ?_ ((Y.G.mono_left (Y.times_le.2 (this.2 (t := T)))).trans (Y.G.closure_left ..).le)
  rw [g.θ, g.w, g.B]; exact (h.len_denom holds.set le holds.power (power_mem holds.pos) rfl T).ge

variable (nice : Nice 𝔾 Y C) (small : 𝓒.IsSmall S C₀)
include nice small

theorem Push.local (le : t ≤ τ) (l) (r : T ∈ rationalSubring) {ξ} (x : ξ ∈ Y.Γ T) : ξ ∈ cl Y.toSpace (rel Φ t (𝓒.set ⊥)) T ↔ ∀ i, ξ ∈ cl Y.toSpace (rel Φ t (𝓒.coset l i)) T := by
  obtain ⟨T, rfl⟩ : ∃ q : ℚ, q = T := r
  refine ⟨fun m i => cl_le (h.rel_le nice holds.set (holds.coset i) le (coset_subset i)) m, fun m => ?_⟩
  rw [← part_univ l]
  refine glue_cosets small (fun U => cl Y.toSpace (rel Φ t U) T) _ (fun _ _ sep e => e ▸ h.inf_le nice (holds.part _ _) (holds.part _ _) (e ▸ holds.part _ _) le sep T)
    ⟨?_, by simpa⟩
  simpa [sub_smul] using add_mem (idealSections_smul (D := T) ((h.isGens (t := t) (holds.part l ∅)).secs (.inl rfl)) x (zero_add _))
    (idealSections_smul (h.eqn_mem nice (p := (0, 1)) (holds.part l ∅) le ⟨𝓢.one_mem, nearly_empty 1⟩) x (by simp))

theorem Push.mem_idealSections_of_forall_coset (le : t ≤ τ) (l) (r : T ∈ rationalSubring) {f} (m : ∀ i, f ∈ secs Y.toSpace (rel Φ t (𝓒.coset l i)) T) : f ∈ secs Y.toSpace (rel Φ t (𝓒.set ⊥)) T :=
  have mem := (m (rep_spec (Subgroup.one_mem _)).exists.choose).1
  nice.mem_idealSections_of_im_le_cl (h.isGens holds.set) mem fun n => Y.times_le.2 fun ξ x =>
    (h.local holds nice small le l (add_mem r ⟨1 / (n + 1), by simp⟩) (Y.smul_mem mem x)).2 fun i => (m i).2 ξ x

theorem Push.exists_glued (big : 2 * C₀ ≤ k) (pos : 0 ≤ t) (le : t + k ≤ τ) : ∃ W : Labelled 𝓒 Φ Y t, Glued k W := by
  have ex (l c) : ∃ a : R, ∀ i, a - (if c = i then mat Φ (t + k) (power S k) else 0) ∈ secs Y.toSpace (rel Φ (t + k) (𝓒.coset l i)) k := by
    obtain ⟨a, x, y⟩ := nice.split (h.isGens (t := t + k) (holds.coset c)) (h.isGens (t := t + k) (holds.part l {c}ᶜ)) <| ideal_sections_mono (by
      rw [modulo, down, Set.image_union, Set.insert_union_distrib]; rfl) <|
        h.mat_mem_idealSections_modulo nice holds.power (Set.union_subset (holds.coset c) (holds.part l {c}ᶜ)) (basis_countable.union basis_countable) le
          (fun T lt => power_glues h.pure small big (by simpa [Layer.deg_apply, pos] using lt.le) c) fun D => nonpos_iff_eq_zero.1 <| by
            rw [gens, Set.image_union]; exact (Layer.excess_union_le₂ ..).trans (by rw [basis_spans (h.spans _), basis_spans (h.spans _), add_zero])
    refine ⟨a, fun i => ?_⟩
    split_ifs with e
    · exact e ▸ sub_mem_comm_iff.1 y
    · rw [sub_zero]
      exact ideal_sections_le (h.rel_le nice (holds.part _ _) (holds.coset i) le (Set.subset_iUnion₂ (s := fun i _ => 𝓒.coset l i) i (by simpa using Ne.symm e))) x
  choose a near using ex
  have mθ := h.mat_mem (t := t + k) holds.power
  have mem (l c) : a l c ∈ sec R k := by simpa using add_mem (near l c c).1 mθ
  refine ⟨⟨k, rel Φ (t + k) (𝓒.set ⊥), mat Φ (t + k) (power S k), a, cast_mem k, h.isGens holds.set,
    fun l => .of_iff nice (fun c => h.isGens (holds.coset c)) (h.isGens holds.set) (mem l) fun T r ξ x => ?_,
    fun l => h.mem_idealSections_of_forall_coset holds nice small le l (cast_mem k) fun i => sub_mem_comm_iff.1 (by simpa using sum_mem (t := .univ) fun c _ => near l c i),
    fun {l l'} c deep => ?_⟩, rfl, rfl, rfl, near⟩
  · rw [h.local holds nice small le l (add_mem (cast_mem k) r) (sum_mem fun c _ => Y.smul_mem (mem l c) (x c))]
    refine forall_congr' fun i => .trans ?_ (h.denom nice (holds.coset i) le (by linarith [holds.pos]) holds.power (power_mem holds.pos) rfl r (x i))
    have := sum_mem (t := .univ) fun c _ => (near l c i).2 _ (x c)
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
    exact ⟨fun m => (Submodule.sub_mem_iff_right _ m).1 this, fun m => (Submodule.sub_mem_iff_left _ m).1 this⟩
  choose π sub using exists_parent (𝓒 := 𝓒) deep
  refine ⟨({i | c = π i} : Finset _), h.mem_idealSections_of_forall_coset holds nice small le l' (cast_mem k) fun i => ?_⟩
  simpa using sub_mem (ideal_sections_le (h.rel_le nice (holds.coset _) (holds.coset i) le (sub i)) (near l c (π i))) (sum_mem (t := {i | c = π i}) fun c _ => near l' c i)

theorem Glued.moves [Countable ℒ] {𝓙 : Filter ((ℕ → R) → R)} [CountableInterFilter 𝓙] [𝓙.NeBot] (glued : Glued k W) (le : t + k ≤ τ) (j : IsJumps Y 𝓙) {g : 𝔾} {γ : ℕ → 𝔾}
    (terms : ∀ f : R, ∀ᶠ J in 𝓙, J (γ · • f) = g • J fun _ => f) (moves : ∀ m, W.Moves (γ m)) (tight : ∀ t ≤ τ, ∀ᶠ J in 𝓙, ∃ κ : (QuaternionForms.consts R)ˣ,
      (∀ l Z, Takes Y.toSpace 0 κ.1.1 (subsequenceGens J (rel Φ t (part 𝓒 l Z))) (rel Φ t (part 𝓒 l Z))) ∧ ∃ b ∈ sec R 0, κ.1.1 * J (fun _ => mat Φ t (power S k)) = mat Φ t (power S k) * b) :
    W.Moves g := by
  refine W.moves_of_terms nice j terms moves ?_ fun l c => (tight t (by linarith [holds.pos])).mono fun _ => .imp fun _ m => by simpa using m.1 l {c}
  filter_upwards [tight _ le, (eventually_countable_ball W.gens.count).2 fun p m => j.mem (W.gens.rat p m) fun _ => W.gens.mem p m, eventually_countable_forall.2 fun l =>
    eventually_all.2 fun c => (j.sub (W.a l c) (mat Φ (t + k) (power S k))).and <| eventually_all.2 fun i =>
      j.secs nice (h.isGens (holds.coset i)) (cast_mem k) fun _ => glued.a l c i] with J ⟨κ, takes, b, mb, eq⟩ mem each
  have toB : Takes Y.toSpace 0 κ.1.1 (subsequenceGens J W.B) W.B := by rw [glued.B, ← part_univ ⊥]; exact takes ..
  refine ⟨κ, .of_gens toB.mem (Set.forall_mem_image.2 ?_), toB⟩
  rintro p (⟨⟨l, c⟩, rfl⟩ | m)
  · have : κ.1.1 * J (fun _ => W.a l c) - W.a l c * b ∈ secs Y.toSpace W.B W.w := by
      rw [glued.B, glued.w]
      refine h.mem_idealSections_of_forall_coset holds nice small le l (cast_mem k) fun i => ?_
      have := sub_mem ((part_single i ▸ takes l {i}).secs (w' := k) ((each l c).2 i)) (ideal_sections_mul (glued.a l c i) mb)
      split_ifs at this
      · simpa [(each l c).1, mul_sub, sub_mul, eq] using this
      · simpa using this
    simpa using add_mem (ideal_sections_mono (J := W.A) Set.subset_union_right this) (ideal_sections_mul (W.a_mem l c) mb)
  exact ideal_sections_mono Set.subset_union_right (toB.secs (mem_ideal_sections ⟨p, m, rfl⟩ (mem p m)) rfl)

theorem Glued.embedsInTwist_of_glued {W₀ : Labelled 𝓒 Φ Y t₀} {p q} {d : ℚ} (g : Glued k W) (g₀ : Glued k W₀) (swaps : Swaps S (𝓒.set ⊥) t₁ p q) (mp : p ∈ 𝓢.all) (mq : q ∈ 𝓢.all)
    (e : t + p.1.1 = t₁) (e₀ : t₀ + q.1.1 = t₁) (eq : q.1.2 + d = p.1.2) (le : t + k ≤ τ) (le₀ : t₀ + k ≤ τ) (le₁ : t₁ + k ≤ τ) : W.EmbedsInTwist W₀ d := fun u u₀ mu spans => by
  replace eq : (q.1.2 + d : ℝ) = p.1.2 := mod_cast eq
  have w := g.w; have w₀ := g₀.w
  have gB := h.isGens (t := t₁ + k) holds.set
  obtain ⟨ψ, mψ, null⟩ := nice.solve (a := d) (h.isGens (t := t₁) holds.set) (h.mat_mem (t := t₁) mq) (e := eq) <| ideal_sections_mono (by
    rw [modulo, down, Set.image_insert_eq, Set.insert_comm]; rfl) <| h.mat_mem_idealSections_modulo nice mp (Set.insert_subset mq holds.set) (basis_countable.insert q)
      (by linarith [holds.pos]) (fun _ => swaps.zero) fun D => nonpos_iff_eq_zero.1 <| by
        rw [gens, Set.image_insert_eq, Set.insert_eq]; exact (Layer.excess_union_le₂ ..).trans (add_nonpos (S.G.self _).le (basis_spans (h.spans _) D).le)
  have comm {p t} (m : p ∈ 𝓢.all) (e : t + p.1.1 = t₁) : mat Φ (t₁ + k) p * mat Φ (t + k) (power S k) = mat Φ (t₁ + k) (power S k) * mat Φ t₁ p := by
    rw [h.mat_mul m holds.power (by linarith), h.mat_mul holds.power m rfl, add_comm p.1, (Square.theta_comm _ p.2).eq]
  have left {U} (s : basis S U ⊆ 𝓢.all) := h.takes nice (t₀ := t + k) s le₁ mp (by linarith)
  have right {U} (s : basis S U ⊆ 𝓢.all) := h.takes nice (t₀ := t₀ + k) s le₁ mq (by linarith)
  have m₀ := mul_mem_sec (h.mat_mem (t := t₁ + k) mq) spans.mem.1
  have takes : Takes Y.toSpace p.1.2 (mat Φ (t₁ + k) p) W.A (insert (q.1.2 + W₀.w, mat Φ (t₁ + k) q * u₀) (rel Φ (t₁ + k) (𝓒.set ⊥))) := .of_gens (h.mat_mem mp) <| by
    rintro x (⟨⟨l, c⟩, rfl⟩ | m)
    · obtain ⟨f, mf, lift⟩ := spans.lift nice le_rfl (W₀.a_mem l c) mψ
      have : mat Φ (t₁ + k) p * W.a l c - mat Φ (t₁ + k) q * (W₀.a l c * ψ) ∈ secs Y.toSpace (rel Φ (t₁ + k) (𝓒.set ⊥)) (p.1.2 + W.w) := by
        refine h.mem_idealSections_of_forall_coset holds nice small le₁ l (add_mem (cast_mem _) W.rat) fun i => ?_
        have := sub_mem ((left (holds.coset i)).secs (w' := p.1.2 + W.w) (g.a l c i)) ((right (holds.coset i)).secs (ideal_sections_mul (g₀.a l c i) mψ rfl))
        split_ifs at this
        · convert add_mem this (ideal_sections_le (h.rel_le nice holds.set (holds.coset i) le₁ (coset_subset i))
            ((h.takes nice holds.set le₁ holds.power rfl).secs null (by dsimp; linarith))) using 1
          simp only [mul_sub, sub_mul, ← mul_assoc, comm mp e, comm mq e₀]; abel
        · simpa using this
      rw [g₀.B] at lift
      convert add_mem (ideal_sections_mono (Set.subset_insert ..) (add_mem this ((right holds.set).secs lift))) (ideal_sections_mul (mem_ideal_sections (Set.mem_insert ..) m₀) mf) using 1
      simp [mul_sub, mul_assoc]
    exact ideal_sections_mono (Set.subset_insert ..) ((left holds.set).secs (g.B ▸ W.gens.secs m) rfl)
  obtain ⟨f, mf, null⟩ := nice.solve (a := d) gB m₀ (takes.secs mu rfl)
  refine ⟨f, mf, fun s r ξ x => ?_⟩
  rw [g.B, g₀.B, ← h.denom nice holds.set le₁ le mp swaps.left (by linarith) (add_mem W.rat r) (Y.smul_mem mu.1 x),
    ← h.denom nice holds.set le₁ le₀ mq swaps.right (by linarith) (add_mem W₀.rat (add_mem (cast_mem d) r)) (Y.smul_mem spans.mem.1 (Y.smul_mem mf x)),
    show q.1.2 + (W₀.w + (d + s)) = p.1.2 + (W.w + s) by linarith]
  have := null.2 ξ x
  simp only [sub_smul, mul_smul, add_assoc] at this
  exact ⟨fun m => (Submodule.sub_mem_iff_right _ m).1 this, fun m => (Submodule.sub_mem_iff_left _ m).1 this⟩

end FormsAsCovers.Blur.ModuleRanks.Formula
