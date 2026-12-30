import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.CellMembership
import Gln.GaussianModel.SteinbergRankThree.Generation.Modules.TestProducts

namespace SteinbergRankThree.Orbit
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology Surface Var CoordinateGeneration CoordinateGeneration.Modules

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Tensor L] {G : HaarGroup} {P ι : Type} [MulAction G P] [Finite ι] {S : Surface Ω G P} {v : S.Var}
  {j : PartialFieldEmb v.const L} {z : Ω.Sub Unit → L.Sub Unit} {H : Set G} {x : P}

theorem fails_of_small {U : Type} [Fintype U] {R : Set Site} {Z Q : L.Sub Unit} {K : U → L.Sub Unit} {r : ℝ} (p : 0 < r) (a : On R Z) (b : On R Q)
    (k : ∀ u, On R (K u)) (e : ∀ u, exc Z (K u) = r) (l : ∀ u, Q ≤ K u) (s : exc Z Q ≤ 1 / 2 * (Fintype.card U * r)) : Fails R Z K r (1 / 2) := by
  refine ⟨p, a, k, fun u _ _ y y' => e u ▸ excess_inf_sup_eq_mul a (k u) y y', fun {κ _ Y Y'} y y' => le_trans ?_ (le_excess_cokernel_of_small_jets _ (Q.pow κ ⊔ Y') _)⟩
  have n u : exc (Q.pow κ ⊔ Y') ((K u).pow κ ⊔ Y') = 0 := excess_eq_zero₂.2 (by gcongr; exact l u)
  simp only [n, excess_pow_inf_eq_mul a (k _) y y', excess_pow_inf_eq_mul a b y y', e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right s (exc_nonneg Y Y')]

variable (j z) in
abbrev Misses (t : Test G) (x : P) (T T' : Frame Ω G P) (β : Profile G) : Prop := Fails (T.sites ∪ T'.sites) (j T.space ⊓ j T'.space)
  (fun u => j (T.K (t.move u • x) β) ⊔ z (T'.K (t.move u • v.pt) β)) (T.unit * β.area * (T'.unit * β.area)) (1 / 2)

variable (j z H) in
def Sparse : Prop := ∀ᶠ α in thin G, ∀ δ > 0, ∀ᶠ T in v.huge, ∃ Q, On T.sites Q ∧ exc (j T.space) Q ≤ δ * rk T.space ∧ ∀ g ∈ H, Q ≤ z (T.K (g • v.pt) α)

variable (h : Extends j z)
include h

theorem Extends.excess_kernel_smul {T : Frame Ω G P} {β} (m : T ∈ v.frames) (f : S.Fits T β) (g : G) : exc (j T.space) (z (T.K (g • v.pt) β)) = T.unit * β.area := by
  have k := regular_K_smul m f g
  rw [← h.const (v.const_space m), excess_of_ge₂ (h.mono k (regular_space m) (by simp)), h.rk_eq k, h.rk_eq (regular_space m), ← excess_of_ge₂ (by simp), S.exc_K f]

theorem Sparse.misses (s : Sparse j z H) {α : Profile G} (p : 0 < α 1) {δ : ℝ} (q : 0 < δ) : ∃ (W : ℝ) (β χ : Profile G) (Z : Set Site),
    Z.Countable ∧ β.Inside χ ∧ χ ≤ α ∧ ∀ t : Test G, (∀ u, t.move u ∈ H) → W ≤ t.width → δ * t.width ^ 4 ≤ Fintype.card t.U →
      ∀ T ∈ v.frames, ∀ T' ∈ v.frames, T.width = t.width → T'.width = t.width → Disjoint T.sites T'.sites → Disjoint Z T'.sites →
        S.Fits T' χ ∧ ∀ x, v.Rational x → Misses j z t x T T' β := by
  obtain ⟨ψ, one, small, -⟩ := exists_profile_nhds S.nhd_mem
  replace small : tsupport ⇑(α ⊓ ψ) ⊆ S.nhd := (tsupport_subset inf_le_right).trans (closure_minimal small S.compact_nhd.isClosed)
  replace p : 0 < (α ⊓ ψ) 1 := by simpa [one.self_of_nhds]
  have le : α ⊓ ψ ≤ α := inf_le_left
  generalize α ⊓ ψ = χ at *
  obtain ⟨β, n, l, s⟩ := (thin_ne_zero.and ((thin_le_profile (ψ := χ.lower (χ 1 / 2)) (by simpa)).and s)).exists
  replace n := area_pos.2 n
  have i : β.Inside χ := ⟨_, half_pos p, l⟩
  obtain ⟨W, Z, c, s⟩ := (s (δ * β.area ^ 2 / 2) (by positivity)).and (huge_fits v small)
  refine ⟨W, β, χ, Z, c, i, le, fun t mem w card T m T' m' e e' d o => ?_⟩
  obtain ⟨⟨Q, a, b, k⟩, f⟩ := s T' m' (e' ▸ w) o
  refine ⟨f, fun x r => ?_⟩
  replace f := f.mono i.le
  have u := T.unit_pos
  have u' := T'.unit_pos
  have t₀ := j.on (v.const_space m) T.on_space
  have t₁ := j.on (v.const_space m') T'.on_space
  have k₀ (g : G) := j.on (r.smul g T m β) (T.on_K ..)
  have k₁ g := h.on (regular_K_smul m' f g) (T'.on_K ..)
  refine fails_of_small (by positivity) ((On _).inf (On.inl t₀) (On.inr t₁)) (On.inr a) (fun _ => (On _).sup (On.inl (k₀ _)) (On.inr (k₁ _)))
    (fun u => ?_) (fun u => le_sup_of_le_right (k _ (mem u))) ?_
  · rw [excess_inf_sup_eq_mul t₀ (k₀ _) (On.compl t₁ d) (On.compl (k₁ _) d), h.excess_kernel_smul m' f, j.exc_apply_apply (v.const_space m) (r.smul _ T m β),
      S.exc_K (f.of_width_le (v.subset m) (e'.trans e.symm).le)]
  rw [← bot_sup_eq Q, excess_inf_sup_eq_mul t₀ (On _).bot (On.compl t₁ d) (On.compl a d)]
  grw [b, ← card]
  · rw [excess_bot₂, j.rk_eq (v.const_space m), T.rk_space, T'.rk_space, e, e']; linarith
  · exact exc_nonneg ..

theorem meets {m : ℕ} {t : Fin m → Test G} {T T' : Fin m → Frame Ω G P} {α β χ : Fin m → Profile G} {E} (r : v.Rational x)
    (f : ∀ i, Misses j z (t i) x (T i) (T' i) (β i)) (d : Pairwise fun i j => Disjoint ((T i).sites ∪ (T' i).sites) ((T j).sites ∪ (T' j).sites))
    (m₁ : ∀ i, T i ∈ v.frames) (m₂ : ∀ i, T' i ∈ v.frames) (w : ∀ i, S.Fits (T' i) (χ i)) (a : ∀ i, (β i).Inside (χ i)) (b : χ ≤ α)
    (k : ∀ᶠ T₀ in v.huge, Kills t x α 0 E T₀ T T') : ∀ᶠ c in v.cells, ¬j (c.1.K x 0) ≤ j (c.1.K x E) ⊔ z (c.1.K v.pt c.2) := by
  have inside (i) (g : G) : ((β i).about g).Inside ((χ i).about g) :=
    inside_iff.2 ((inside_iff.1 (a i)).imp fun δ h => ⟨h.1, fun u => by simpa using h.2 _⟩)
  filter_upwards [k.prod_inl _, v.isCell 0 Set.countable_empty,
    eventually_all.2 fun i => v.isCell (S.bound * (χ i).peak) ((T i).countable.union (T' i).countable),
    eventually_all.2 fun i => eventually_all.2 fun u => v.cells_thin (inside i ((t i).move u)).inGraphs] with ⟨T₀, ε⟩ k cell off gr l
  have r₀ := r T₀ cell.mem
  have r₁ i g := r.smul g _ (m₁ i)
  have s₁ i := v.const_space (m₁ i)
  have s₂ i := v.const_space (m₂ i)
  have c i (g : G) : v.const (T₀.D (T' i) ((χ i).about g)) := by
    simpa [Frame.D_translate_left] using v.const_D (v.translate_mem cell.mem g⁻¹) (m₂ i) (Set.disjoint_union_left.1 (off i).off).2.symm
      (((off i).fits_of (w i).small le_rfl).translate _) (w i)
  have o A i := On.compl (j.on (r₀ A) (T₀.on_K ..)) (off i).off
  have p : 0 < exc (j (T₀.K x 0)) (z (T₀.K v.pt ε)) := by
    rw [T₀.K_zero, ← one_smul G v.pt, h.excess_kernel_smul cell.mem cell.fits]; exact mul_pos T₀.unit_pos (area_pos.2 cell.ne)
  have e := excess_le_of_le_relations f d (by norm_num) (o 0) (fun i => On.compl (h.on cell.regular (T₀.on_K ..)) (off i).off) (o E)
    (j.mono (r₀ _) (r₀ _) (T₀.K_anti x (by simp))) ?_
  · replace l := excess_mono₃ l (le_refl (z (T₀.K v.pt ε)))
    rw [exc.eq_1 (_ ⊔ _), sup_right_idem, ← exc.eq_1] at l
    linarith [mul_pos (pow_pos one_half_pos m) p]
  have e (Z A) : T₀.space ⊓ Z ⊓ T₀.K x A = Z ⊓ T₀.K x A := by rw [inf_assoc, inf_eq_right.2 (inf_le_of_right_le (T₀.K_le ..))]
  simp only [Kills, e] at k
  replace k := k.trans (sup_le_sup_left (Lin.Sub.inter_mono fun u => Lin.Sub.comap_mono _ (Finset.sup_mono_fun fun i _ => sup_le_sup
    (inf_le_of_right_le (((T i).K_smul ..).ge.trans ((T i).K_anti _ ((a i).le.trans (b i))))) (inf_le_of_right_le (T₀.D_anti _ (about_mono (b i) _))))) _)
  replace k := j.mono (by in_class) (by in_class) k
  simp (disch := (intros; in_class)) only [j.map_pow, j.map_inf, j.map_sup, j.map_finsetInf, j.map_finsetSup, j.map_map, j.map_inter, j.map_comap] at k
  refine k.trans (sup_le_sup_left (Lin.Sub.inter_mono fun u => Lin.Sub.comap_mono _ (Finset.sup_le fun i _ => ?_)) _)
  grw [← Finset.le_sup (Finset.mem_univ i) (f := fun i => j _ ⊔ z _)]
  have := h.D_le (c i _) cell.regular ((T' i).K_smul .. ▸ regular_K_smul (m₂ i) ((w i).mono (a i).le) _)
    (Set.disjoint_union_left.1 (off i).off).2.symm (gr i (u i))
  rw [h.const (c ..), ← Frame.K_smul] at this
  exact (sup_le_sup_left this _).trans (by order)

theorem Sparse.meets (s : Sparse j z H) {A : Set P} (k : Frame.HasUniformTests v.frames H A) : ∃ (E : Profile G) (C : Set G), IsCompact C ∧
    ∀ x ∈ A, v.Rational x → ∃ g ∈ C, ∀ᶠ c in v.cells, ¬j (c.1.K (g • x) 0) ≤ j (c.1.K (g • x) E) ⊔ z (c.1.K v.pt c.2) := by
  choose! W β χ Z c a b f using fun α p δ => s.misses h (α := α) (δ := δ) p
  obtain ⟨m, t, E, w, C, l, o, k⟩ := k W
  choose δ q wide card using fun i => (l i).dense
  have p i := (l i).profile_pos
  obtain ⟨T, e, d⟩ := v.exists_frames_off (Set.countable_iUnion fun i => c _ (p i) _ (q i)) fun a : Fin m ⊕ Fin m => (l (a.elim id id)).pos
  replace f i := f _ (p i) _ (q i) _ (l i).mem (wide i) (card i) _ (e (.inl i)).1 _ (e (.inr i)).1 (e _).2.1 (e _).2.1 (d nofun)
    (Set.disjoint_iUnion_right.1 (e _).2.2 i).symm
  refine ⟨E, C, o, fun x n r => (k x n).imp fun g k => ⟨k.1, Orbit.meets h (r.smul g) (fun i => (f i).2 _ (r.smul g)) (fun i j n => ?_)
    (fun _ => (e _).1) (fun _ => (e _).1) (f · |>.1) (fun i => a _ (p i) _ (q i)) (fun i => b _ (p i) _ (q i)) ?_⟩⟩
  · simp only [Set.disjoint_union_left, Set.disjoint_union_right]
    refine ⟨⟨d ?_, d ?_⟩, d ?_, d ?_⟩ <;> simp [n]
  filter_upwards [huge_off v (Set.countable_iUnion fun a => (T a).countable) w] with T₀ ⟨m₀, d₀, w₀⟩
  replace d₀ := Set.disjoint_iUnion_right.1 d₀
  have : (0 : ℝ) • E = 0 := by ext; simp
  simpa [this] using k.2 1 one_pos T₀ (T <| .inl ·) (T <| .inr ·) ⟨m₀, fun _ => ⟨(e _).1, (e _).1⟩, by simp [(e _).2.1], fun _ => ⟨d₀ _, d₀ _⟩,
    by rintro (a | a) (b | b) n <;> exact d n⟩ (by simpa)

end SteinbergRankThree.Orbit
