import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.FrameInclusion.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.KernelDetermination

noncomputable section

namespace SteinbergRankThree.Frame
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {T T' : Frame Ω G P} {α β ψ : Profile G} {ε η : ℝ} {Q Q' : Ω.Sub Unit}

variable (T T' α ε) in
def Matches : Prop := ∃ (Q Q' : Ω.Sub Unit) (Δ : Ω.Sub (Unit ⊕ Unit)), On T.sitesᶜ Q ∧ On T'.sitesᶜ Q' ∧ 0 < rk Q ∧ T.unit * rk Q = T'.unit * rk Q' ∧
  Δ.relImage ⊥ = ⊥ ∧ ∀ ψ, ψ = 0 ∨ ψ = α → ∀ x, dist (Δ.relImage (T.K x ψ ⊓ Q)) (T'.K x ψ ⊓ Q') ≤ ε * (T.unit * rk Q)

theorem excess_kernel_inf_le (o : On T.sitesᶜ Q) (l : α ≤ β) (x) : exc (T.K x α ⊓ Q) (T.K x β ⊓ Q) ≤ (β.area - α.area) * (T.unit * rk Q) := by
  have := T.exc_le x l
  rw [excess_of_ge₂ (T.K_anti x l)] at this
  rw [excess_of_ge₂ (inf_le_inf_right _ (T.K_anti x l)), (On.indep_compl (T.on_K ..) o).rk_inf, (On.indep_compl (T.on_K ..) o).rk_inf]
  nlinarith [rk_nonneg Q]

variable [Complete Ω] {S : Surface Ω G P}

theorem rk_K_inf (a : S.Fits T α) (o : On T.sitesᶜ Q) (x) : rk (T.K x α ⊓ Q) = (T.width ^ 2 - α.area) * (T.unit * rk Q) := by
  rw [(On.indep_compl (T.on_K ..) o).rk_inf, S.rk_K a]; ring

omit [Complete Ω] in
theorem rk_space_inf (o : On T.sitesᶜ Q) : rk (T.space ⊓ Q) = T.width ^ 2 * (T.unit * rk Q) := by
  rw [(On.indep_compl T.on_space o).rk_inf, T.rk_space]; ring

theorem excess_ker_le {f : Ω.Map Unit Unit} {x} (b : S.Fits T β) (b' : S.Fits T' β) (o : On T.sitesᶜ Q) (o' : On T'.sitesᶜ Q')
    (u : T.unit * rk Q = T'.unit * rk Q') (near : ∀ z, exc (T.K z β ⊓ Q) (f.preimage (T'.K z β ⊓ Q')) ≤ η)
    (onto : T'.space ⊓ Q' ≤ f.image (T.space ⊓ Q) ⊔ T'.K x β) (y) : exc (T.space ⊓ Q ⊓ f.ker) (T.K y β) ≤ η := by
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨z, h⟩ := (S.isMeet_pow b.toWide (T.space ⊓ Q ⊓ f.ker)).exists_add_lt (S.isMeet_pow b'.toWide (f.image (T.space ⊓ Q))) y x p
  simp only [Lin.Sub.pow_unit] at h
  have h₁ := (excess_mono₃ onto le_rfl).trans (excess_sup_le₂ _ _ (T'.K x β))
  rw [excess_self₃, excess_eq_rank_sub_rank_inf₂ (T'.space ⊓ Q'), inf_right_comm, inf_eq_right.2 (T'.K_le ..), rk_K_inf b' o', rk_space_inf o', ← u, excess_eq_rank_sub_rank_inf₂] at h₁
  have h₂ := Including.excess_image_eq_excess_preimage₄ f (T.space ⊓ Q) (T'.K z β)
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at h₂
  have h₃ : exc (T.space ⊓ Q ⊓ f.ker) (T.K z β) ≤ exc (T.space ⊓ Q ⊓ f.preimage (T'.K z β)) (T.K z β ⊓ Q) :=
    excess_mono₃ (inf_le_inf_left _ (f.preimage_mono bot_le)) inf_le_left
  have h₄ := (excess_inf_le₂ (T.K z β ⊓ Q) (T.space ⊓ Q) (f.preimage (T'.K z β))).trans
    (add_le_add (excess_eq_zero₂.2 (inf_le_inf_right _ (T.K_le ..))).le ((excess_mono₃ le_rfl (f.preimage_mono inf_le_left)).trans (near z)))
  rw [excess_swap₂ (T.K z β ⊓ Q), excess_eq_rank_sub_rank_inf₂ _ (T.K z β), rk_K_inf b o] at h₃
  rw [excess_eq_rank_sub_rank_inf₂]; linarith [rk_space_inf o]

theorem Feeds.matches (h : T.Feeds T') (a : S.Fits T α) (a' : S.Fits T' α) (e : 0 < ε) : T.Matches T' α (T'.width ^ 2 - T.width ^ 2 + ε) := by
  obtain ⟨x, h⟩ := h
  obtain ⟨β, h, b, b', z⟩ := (h.and ((S.thin_fits a.mem).and ((S.thin_fits a'.mem).and thin_ne_zero))).exists
  have := T.unit_pos
  obtain ⟨s, small⟩ := exists_finsetInf_near (T.K · β) (show 0 < ε / 2 * T.unit by positivity)
  rw [S.iInf_K_eq_bot a.mem z] at small
  replace small := (excess_le_dist₂ ..).trans small.le
  rw [excess_bot₂] at small
  obtain ⟨η, p, eq⟩ : ∃ η > 0, (#s + 2) * η = ε / 2 := ⟨ε / 2 / (#s + 2), by positivity, by field_simp⟩
  choose φ out _ _ area using fun ψ : Profile G => ψ.exists_outside univ_mem p
  obtain ⟨V, m, k⟩ := ((out 0).eventually_translate.and ((out α).eventually_translate.and (out β).eventually_translate)).exists_mem
  obtain ⟨Q, Q', f, o, o', q, u, maps, onto⟩ := h V m
  have near {ψ} (h : ∀ g ∈ V, g • ψ ≤ φ ψ) (y) : exc (T.K y ψ ⊓ Q) (f.preimage (T'.K y ψ ⊓ Q')) ≤ η * (T.unit * rk Q) := by
    grw [← Lin.Map.image_le_iff.1 (maps y ψ (φ ψ) h), excess_kernel_inf_le o (out ψ).le, area, add_sub_cancel_left]
  have h₁ (s : Finset P) : exc (T.space ⊓ Q ⊓ f.ker) (s.inf (T.K · β)) ≤ #s * (η * (T.unit * rk Q)) := by
    induction s using Finset.cons_induction with
    | empty => simp [excess_eq_rank_sub_rank_inf₂]
    | cons y s n h => grw [inf_cons, excess_inf_le₂, h, excess_ker_le b b' o o' u (near fun g m => (k g m).2.2.le) onto, card_cons]; push_cast; linarith
  have h₂ : rk (T.space ⊓ Q ⊓ f.ker ⊓ s.inf (T.K · β)) ≤ ε / 2 * T.unit * rk Q := by
    grw [← small, ← (On.indep_compl ((On T.sites).finsetInf fun y _ => T.on_K y β) o).rk_inf]
    exact rk_mono (le_inf inf_le_right (inf_le_of_left_le (inf_le_of_left_le inf_le_right)))
  refine ⟨Q, Q', f.graph, o, o', q, u, f.image_bot, fun ψ c y => ?_⟩
  have fits {T} (a : S.Fits T α) : S.Fits T ψ := by rcases c with rfl | rfl; exacts [S.fits_zero a.mem, a]
  have h₃ := (Including.excess_image_eq_excess_preimage₄ ..).trans_le (near (ψ := ψ) (by rcases c with rfl | rfl; exacts [fun g m => (k g m).1.le, fun g m => (k g m).2.1.le]) y)
  have h₄ : rk (T.K y ψ ⊓ Q ⊓ f.ker) ≤ rk (T.space ⊓ Q ⊓ f.ker) := by grw [T.K_le]
  specialize h₁ s
  change dist (f.image _) _ ≤ _
  rw [excess_eq_rank_sub_rank_inf₂] at h₁
  rw [dist_eq_two_mul_excess, rk_K_inf (fits a') o', ← u]
  linear_combination h₁ + h₂ + 2 * h₃ + h₄ - f.rk_exact (T.K y ψ ⊓ Q) - rk_K_inf (fits a) o y + T.unit * rk Q * eq

variable [IsRich Ω]

theorem exists_keys (m : T ∈ S.frames) (small : tsupport ψ ⊆ S.nhd) (e : 0 < ε) : ∃ (I : Type) (_ : Finite I) (k : I → Key G P), ∃ δ > 0, ∀ U U',
    T.IsCopy U → T.IsCopy U' → U.space = U'.space → U.unit = U'.unit → (∀ i, dist (U.term (k i)) (U'.term (k i)) ≤ δ * U'.unit) →
      ∀ x, exc (U.K x ψ) (U'.K x ψ) ≤ ε * U'.unit := by
  obtain ⟨W, f, -, d⟩ := S.exists_fits_off T.countable small 0
  have u := W.unit_pos
  have e' : 0 < ε / 4 := by positivity
  obtain ⟨δ, p, low⟩ := ψ.exists_lower_area e'
  obtain ⟨χ, out, -, -, high⟩ := ψ.exists_outside univ_mem e'
  obtain ⟨α, a, b, ⟨a', b', margin'⟩, z, margin⟩ := ((S.thin_fits m).and ((S.thin_fits f.mem).and
    ((tendsto_star_thin.eventually ((S.thin_fits m).and ((S.thin_fits f.mem).and out.margin_left))).and
      (thin_ne_zero.and (ψ.inside_lower p).margin_left)))).exists
  obtain ⟨η, q, large⟩ := α.exists_lower_area (half_pos (Divisor.area_pos.2 z))
  have r : 0 < (α.lower η).area := by linarith [Divisor.area_pos.2 z]
  obtain ⟨s, H⟩ := Surface.exists_boxes_copies d.symm α (mul_pos e' r)
  obtain ⟨τ, t, eq⟩ : ∃ τ > 0, (#s + 1) * τ = ε / 4 * (W.unit * (α.lower η).area) :=
    ⟨_ / (#s + 1), by positivity, mul_div_cancel₀ (ε / 4 * (W.unit * (α.lower η).area)) (by positivity)⟩
  refine ⟨s, inferInstance, fun p => .K p.1.1.1 p.1.1.2.1, τ, t, fun U U' c c' sp un near x => ?_⟩
  have := U'.unit_pos
  obtain ⟨g, o, -⟩ := Frame.exists_moves (U.countable.union U'.countable) fun _ : Unit => W
  have ⟨o, o'⟩ := Set.disjoint_union_left.1 (o ()).symm
  have fits {T V φ} (f : S.Fits T φ) (c : T.IsCopy V) : S.full.Fits V φ := ⟨⟨T, f.mem, c⟩, f.small, f.wide.trans c.width.ge⟩
  have k := Frame.IsCopy.move W (g ())
  have h₁ := (Surface.excess_kernel_mul_le (fits f k) (fits a' c) (fits b' k) (fits a c') (fits b k) o o' sp (α.inside_lower q) margin' margin x).trans
    ((H _ _ _ c' k o' sp).trans (add_le_add (sum_le_card_nsmul _ _ (τ * U'.unit) fun p m => (excess_le_dist₂ ..).trans (near ⟨p, m⟩)) le_rfl))
  have h₁ : exc (U.K x χ) (U'.K x (ψ.lower δ)) ≤ ε / 2 * U'.unit := le_of_mul_le_mul_right
    (h₁.trans (by rw [move_unit, nsmul_eq_mul]; linear_combination U'.unit * eq + (mul_pos t this).le)) (mul_pos u r)
  have h₂ := U.exc_le x out.le
  rw [un] at h₂
  linear_combination h₁ + h₂ + U'.exc_le x (ψ.inside_lower p).le + U'.unit * (low + high) + excess_triangle₄ (U.K x ψ) (U.K x χ) (U'.K x ψ) +
    excess_triangle₄ (U.K x χ) (U'.K x (ψ.lower δ)) (U'.K x ψ)

theorem IsCopy.matches (h : T.IsCopy T') (a : S.Fits T α) (e : 0 < ε) : T.Matches T' α ε := by
  obtain ⟨I, _, k, δ, p, H⟩ := exists_keys a.mem a.small (half_pos e)
  obtain ⟨A, Q, Q', Θ, c, d, o, o', t, ⟨n, n'⟩, u, iso, near⟩ := h.exists_iso k (mul_pos p T.unit_pos) Set.countable_empty
  rw [Set.union_empty, Set.disjoint_union_left] at d
  obtain ⟨U, copy, un, -, sp, ker⟩ := IsCopy.exists_image (T := T.times Q n c o d.1) iso ((T.countable.union T'.countable).union c) t
  replace copy := (IsCopy.times ..).trans copy
  have copy' := h.trans (IsCopy.times T' Q' n' c o' d.2)
  have bot : Θ.relImage ⊥ = ⊥ := by rw [relImage_bot, iso.slack]
  have top : Θ.relImage (T.space ⊓ Q) = T'.space ⊓ Q' := S.nonempty.elim fun x => by simpa [K_zero, sp] using (ker x 0).symm
  refine ⟨Q, Q', Θ, On.compl o d.1, On.compl o' d.2, Copying.rk_pos.2 n, u, bot, ?_⟩
  rintro ψ (rfl | rfl) x
  · have := T.unit_pos; have := rk_nonneg Q
    rw [K_zero, K_zero, top, dist_self]; positivity
  have l := H U _ copy copy' sp (un.trans u) (fun i => by
    convert near i using 1
    · cases k i <;> simp [ker, sp, top, bot]
    · rw [times_unit, ← u, mul_assoc]) x
  have r := S.full.rk_K ⟨⟨T, a.mem, copy⟩, a.small, a.wide.trans copy.width.ge⟩ x
  have r' := S.full.rk_K ⟨⟨T, a.mem, copy'⟩, a.small, a.wide.trans copy'.width.ge⟩ x
  simp only [ker, times_K, times_unit, un, ← u, copy.width, times_width, h.width] at l r r'
  rw [dist_eq_two_mul_excess]; linarith

end SteinbergRankThree.Frame
