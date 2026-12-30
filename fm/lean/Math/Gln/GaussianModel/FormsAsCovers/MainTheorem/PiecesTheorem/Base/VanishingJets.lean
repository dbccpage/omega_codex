import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.Curve
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.Equidistribution
import Gln.GaussianModel.Foundations.CurveSquare.Main
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Rules Lin.Sub Filter Topology Sheaf Places Graphs Period.Pieces
variable {L : Lin} [World L] {Z : GaussianFoundations.Flow} {ι : Type} [Finite ι] {α φ χ ψ θ : Z → ℝ} {δ ε : ℝ} {S : Set Site}

theorem sup_inf_of_flat {Ω : Lin} [Ranked Ω] {X Y K : Ω.Sub ι} {r : ℝ} (x : rk (X ⊓ K) = rk X * r) (y : rk (Y ⊓ K) = rk Y * r) (i : rk (X ⊓ Y ⊓ K) = rk (X ⊓ Y) * r)
    (s : rk ((X ⊔ Y) ⊓ K) = rk (X ⊔ Y) * r) : (X ⊔ Y) ⊓ K = X ⊓ K ⊔ Y ⊓ K := .symm <| eq_of_le_of_rk_le (by order) <| by
  have := rk_sup_add_inf (X ⊓ K) (Y ⊓ K)
  rw [← inf_inf_distrib_right] at this
  linear_combination s + i - x - y - this + r * rk_sup_add_inf X Y

@[simp] theorem pullback_one : Z.pullback 1 θ = θ := by ext; simp [Flow.pullback]

section
variable {C : Square L Z} [C.Wide] (F : Factor C) {Y : L.Sub Unit}

theorem eventually_sections (a : C.Alg Y) (b : Bdl Y) (p : 0 < δ) : ∀ᶠ w in atTop, ∀ F : Factor C, w ≤ F.width → On F.sitesᶜ Y → rk Y ≤ rk (F.Γ Y) + δ := by
  have : ∀ᶠ w in atTop, w * (rk Y - δ) ≤ h0 ⊥ Y w :=
    (eventually_ge_atTop (ht Y / δ)).mono fun w l => by linarith [le_h0_bot b le_rfl w, (div_le_iff₀ p).1 l]
  refine (eventually_forall_ge_atTop.2 this).mono fun w h F l o => le_of_mul_le_mul_left ?_ F.width_pos
  linarith [h _ l, F.rk_Γ Y]

theorem one_sub_rk_mul_rk_le_excess (a : C.Alg Y) (o : On F.sitesᶜ Y) (p : IsProfile α) (l : mass α ≤ F.width) : (1 - rk (F.K α)) * rk (F.Γ Y) ≤ exc (F.Γ Y) (F.K α) := by
  have w := F.width_pos; have k := F.rk_K p; have r := F.rk_Γ_K Y p le_rfl
  rw [max_eq_left (sub_nonneg.2 l)] at k; rw [F.T_width, inf_top_eq, ← k] at r
  have one : rk (F.K α) ≤ 1 := by simpa using rk_le_card (F.K α)
  have := le_h0_bot (subbundle_peak Y (F.width * rk (F.K α))) (peak_le ..) F.width
  rw [h0_eq_peak] at r; rw [← F.rk_Γ Y] at this; rw [excess_eq_rank_sub_rank_inf₂]
  exact le_of_mul_le_mul_left (by nlinarith [rk_nonneg (F.K α), ht_nonneg (subbundle_peak Y (F.width * rk (F.K α)))]) w

theorem eventually_values (a : C.Alg Y) (o : On F.sitesᶜ Y) (p : 0 < δ) (l : rk Y ≤ rk (F.Γ Y) + δ) : ∀ᶠ α in C.thin,
    exc (F.Γ Y) (Y ⊔ F.K α) ≤ δ * (1 - rk (F.K α)) ∧ (rk Y - δ) * (1 - rk (F.K α)) ≤ exc (F.Γ Y) (F.K α) ∧ F.width * (1 - rk (F.K α)) = mass α := by
  obtain ⟨η, q, h⟩ := F.values a o _ (div_pos p F.width_pos)
  filter_upwards [C.eventually_diagonal q, C.eventually_mass_le F.width_pos] with α d m
  have k : F.width * (1 - rk (F.K α)) = mass α := by simp [mul_sub, F.rk_K d.thin.1, m]
  refine ⟨?_, le_trans ?_ (one_sub_rk_mul_rk_le_excess F a o d.thin.1 m), k⟩
  · grw [sup_comm, h α d.thin, ← k, ← mul_assoc, div_mul_cancel₀ _ F.width_pos.ne']
  · nlinarith [show rk (F.K α) ≤ 1 by simpa using rk_le_card (F.K α)]
end

variable [Sheaves L] [Places L] [RegularDivisors L] {c : Curve L Z} [MovingDivisors c] [Graphs c] (b : Band c) {X Y : L.Sub ι}

theorem on_jets (x : Off b.toFrame X) (o : On S X) : On (b.sites ∪ S) (b.jets X) := let ⟨T, l, t, e⟩ := o
  ⟨b.sites ∪ T, by gcongr, (c.σ.countable.union b.countable).union t, fun g h => by rw [b.perm_jets x fun s m => h s (.inl m), e g fun s m => h s (.inr m)]⟩

theorem alg_jets (x : Off b.toFrame X) : c.Alg (b.jets X) := by
  obtain ⟨Y, y, t⟩ := mem_closure_iff_seq_limit.1 (b.closure_good x)
  refine (c.closed_alg ι).mem_of_tendsto (b.tendsto_jets y t) (.of_forall fun i => (c.closed_alg ι).mem_of_tendsto (tendsto_remainders _) (.of_forall fun n => ?_))
  exact Class.pack _ (Class.packAlong _ (c.alg_of_const b.const)) (Class.reindex _ (Class.comap _ (Class.sup _ (c.alg_of_const (c.σ.const_Γ ..)) (Class.left _ ((c.graph b.ψ).alg_K _)))))

theorem excess_jets_le (x : Good b.toFrame X) (o : Off b.toFrame Y) (p : IsProfile φ) (q : IsProfile χ) (l : φ ≤ χ) (k : χ ≤ b.ψ)
    (h : ∀ᶠ y : c.Point in c.generic, excMod (y.graph (χ - φ)) X (y Y) ≤ ε) : b.k * exc (b.jets X ⊓ (b.K φ).pow ι) (Y ⊔ (b.K χ).pow ι) ≤ ε := by
  rw [b.jets_eq x]
  refine le_of_tendsto' (((by fun_prop : Continuous fun J : L.Sub ι => b.k * exc (J ⊓ (b.K φ).pow ι) (Y ⊔ (b.K χ).pow ι)).tendsto _).comp (tendsto_remainders b.toFrame)) fun n => ?_
  have := On.mono o.2 b.sub_S; have := Good.off x (b.k + n); have off (φ) := b.off (c.on_K (b.k + n) φ)
  rw [Function.comp, rems, ← down_sup (n := n) b.toFrame b.profile b.mass_eq q k o.2, ← down_K (n := n), ← down_inf]
  refine (mul_exc_down_le b.toFrame (by in_class) (by in_class)).trans ?_
  grw [sup_comm, sup_inf_assoc_of_le _ (left_mono (c.K_anti p b.profile (l.trans k) _)), excess_sup_le₂, excess_eq_zero₂.2 (le_sup_of_le_left (left_mono (c.K_anti q b.profile k _))), zero_add]
  generalize b.k + n = k
  have n := c.σ.const_Γ k (sheaf X)
  obtain ⟨y, fine, d, d', e⟩ := ((Curve.fine (c := c)).and <| (c.eventually_dom (c.alg_of_const n)).and <| (c.eventually_dom o.1).and h).exists
  have u := fine.dom_K p k; have v := fine.dom_K q k; have r := fine.regular (q.sub p l)
  rw [excMod_eq r.integrable r.nonneg x.2 (c.C.bundle_of_constant (y.const _)), y.graph_sub] at e
  rw [← y.emb.exc_apply_apply (Class.inf _ d (Class.left _ u)) (Class.sup _ (Class.left _ v) (Class.right _ d')), y.emb.map_inf d (Class.left _ u),
    y.emb.map_sup (Class.left _ v) (Class.right _ d'), y.emb.map_left u, y.emb.map_left v, y.emb.map_right d', fine.apply_K p, fine.apply_K q, y.map_const n]
  exact (c.σ.vanLaws.layer (Good.dom x) (y.const _) (y.on (On.mono o.2 b.sub_σ)) (fine.regular p) (fine.regular q) (.of_forall (y.graph_mono l)) k).trans e

theorem jets_le (x : Good b.toFrame X) (o : Off b.toFrame Y) (p : IsProfile φ) (q : IsProfile χ) (l : φ ≤ χ) (k : χ ≤ b.ψ) (t : IsProfile θ) (le : χ - φ ≤ θ)
    (h : ∀ᶠ y : c.Point in c.generic, excMod (y.graph θ) X (y Y) ≤ 0) : b.jets X ⊓ (b.K φ).pow ι ≤ Y ⊔ (b.K χ).pow ι :=
  excess_eq_zero₂.1 <| (exc_nonneg ..).antisymm' <| nonpos_of_mul_nonpos_right (excess_jets_le b x o p q l k <| (h.and Curve.fine).mono fun y h =>
    (excMod_mono_left (h.2.regular t).integrable (.of_forall (y.graph_mono le)) ..).trans h.1) b.pos

variable [PurePlaces c] [GraphHeights c] [GraphBoxes c]

theorem Γ_le_jets {X : L.Sub Unit} (x : Off b.toFrame X) : b.factor.Γ X ≤ b.jets X := by
  obtain ⟨B, ⟨g, l⟩, e⟩ := b.exists_Γ X
  have y : Good b.toFrame B := ⟨⟨c.square.reg_alg g.1.1, g.1.2⟩, g.2⟩
  refine e.trans_le (le_trans ?_ (b.jets.mono (b.closure_good y.1) (b.closure_good x) l))
  have (U : L.Sub (Fin b.k)) : down (n := 0) b.toFrame (U.left Unit) = (pack b.Φ U).pow Unit := by
    rw [down, ← left_comap, ← b.packing.pack_right]; congr 1; ext; simp
  grw [b.jets_eq y, ← (remainders_mono b.toFrame).ge_of_tendsto (tendsto_remainders _) 0, Frame.sec, Frame.put, ← pow_unit (Q := pack ..), ← this]
  exact down_mono _ (le_sup_of_le_left fun _ => by simpa using (· ()))

variable (c) in
def Triangle (δ : ℝ) (θ ψ : Z → ℝ) : Prop := ∀ (b : Band c) (G : Factor c.square) ⦃z α φ χ⦄, Disjoint G.sites b.sites → Thin δ z α →
  IsProfile φ → IsProfile χ → φ ≤ χ → χ ≤ b.ψ → χ - φ ≤ Z.pullback z θ → G.K ψ ⊓ b.K φ ≤ b.jets (G.K α) ⊔ b.K χ

variable (c) in
theorem eventually_triangle (w : Within θ ψ) (o : IsOpenProfile ψ) : ∀ᶠ δ in 𝓝[>] 0, Triangle c δ θ ψ := by
  obtain ⟨ψ', el, w, sub⟩ := c.square.exists_elementary w o
  obtain ⟨ξ, mid, w₁, w₂⟩ := c.square.exists_elementary w el.isOpen
  obtain ⟨δ₁, p₁, lead⟩ := Factor.leading c.square w₂ el.isOpen
  obtain ⟨δ₂, p₂, fits⟩ := c.square.exists_fits w₁.adj mid.isOpen.adj
  filter_upwards [Ioo_mem_nhdsGT p₁] with δ d b G z α φ χ off thin p q l k le
  grw [G.K_anti sub.profile o.profile (sub.le o)]
  refine excess_eq_zero₂.1 (le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (exc_nonneg ..))
  obtain ⟨W, wide⟩ := (eventually_sections (G.alg_K ψ') (G.subbundle_K_of_elementary el) (half_pos e)).exists
  obtain ⟨H, big, ap⟩ := c.square.exists_factor (b.factor.countable.union G.countable) W
  obtain ⟨u : Disjoint b.sites _, v⟩ := Set.disjoint_union_left.1 ap
  have y := On.mono (G.on_K ψ') v.subset_compl_right
  obtain ⟨β, ⟨val, gen, r⟩, diag⟩ := ((eventually_values H (G.alg_K ψ') y (half_pos e) (wide H big y)).and (c.square.eventually_diagonal p₂)).exists
  have fin := (mid.fin.adj.shift z).1
  have t : IsProfile (Z.pullback z θ) := by simpa [adj_shift] using (w.isOpen.adj.shift z).adj.profile
  have oH (φ) : Off b.toFrame (H.K φ) := ⟨H.alg_K _, On.mono (H.on_K _) u.subset_compl_left⟩
  have oG : Off b.toFrame (G.K α) := ⟨G.alg_K _, On.mono (G.on_K _) off.subset_compl_right⟩
  have oM : On b.sitesᶜ (H.Γ (G.K ψ')) := H.on_Γ u.subset_compl_left (On.mono (G.on_K _) off.subset_compl_right)
  have layer := jets_le b ⟨oH _, H.bundle_kernel_of_finite fin⟩ (oH β) p q l k t le <| by
    have := H.len_box fin.profile diag.thin.1 t (by simpa [adj_shift] using fits z 1 β diag.thin) (H.reg_K _) (H.bundle_kernel_of_finite fin) (H.on_K _) le_rfl
    filter_upwards [eventually_comap.1 (this.and H.val_K), Curve.fine] with y h fine
    obtain ⟨a, b⟩ := h ⟨y, fine⟩ rfl
    rw [← (b β diag.thin.1).2] at a; rwa [← c.square_graph ⟨y, fine⟩ t]
  have inside : H.Γ (G.K ψ') ⊓ b.K φ ≤ b.jets (G.K α) ⊔ b.K χ ⊔ H.K β := by
    have zero := (IsOpenProfile.zero (Z := Z)).profile
    have flat {X : L.Sub Unit} (x : Off b.toFrame X) : rk (b.jets X ⊓ b.K φ) = rk (b.jets X) * rk (b.K φ) := by
      rw [b.jets.rk_eq (b.closure_good x), ← b.rk_jets_inf x p (l.trans k), pow_unit]
    have x := b.closure_good oG; have y := b.closure_good (oH (Z.shift z (Z.adj ξ)))
    rw [pow_unit, pow_unit] at layer
    grw [← b.jets_const (H.const_Γ _) oM, b.jets.mono (b.closure_good ⟨c.alg_of_const (H.const_Γ _), oM⟩) (Class.sup _ x y) (by simpa using lead v (thin.mono d.2.le) zero zero),
      b.jets.map_sup x y, sup_inf_of_flat (flat oG) (flat (oH _)) (b.jets.map_inf x y ▸ flat (Class.inf _ oG (oH _))) (b.jets.map_sup x y ▸ flat (Class.sup _ oG (oH _))), layer]
    order
  have flat {X : L.Sub Unit} (x : On b.sitesᶜ X) : rk (X ⊓ b.K φ) = rk X * rk (b.K φ) := by simpa [mul_comm] using rk_meet_pow (b.indep_K x φ)
  have ind {X : L.Sub Unit} (o : On (b.sites ∪ G.sites) X) := On.indep o (H.on_K β) ap
  have oK (φ) := ind (On.mono (b.factor.on_K φ) le_sup_left); have oY := ind (On.mono (G.on_K ψ') le_sup_right)
  have a := exc_sup_pow_of_indep (X := G.K ψ' ⊓ b.K φ) (Y := b.jets (G.K α) ⊔ b.K χ) (Class.inf (Apart _) oY (oK φ)) (Class.sup (Apart _) (ind (on_jets b oG (G.on_K _))) (oK χ))
  have s := (excess_mono₃ le_rfl ((sup_inf_of_flat (flat oM) (flat (oH β).2) (flat (Class.inf _ oM (oH β).2)) (flat (Class.sup _ oM (oH β).2))).trans_le
    (sup_le inside (le_sup_of_le_right inf_le_left)))).trans (excess_inf_right_le (G.K ψ') ..)
  have j := rk_sup_pow oY
  rw [pow_unit] at a j; rw [a, exc.eq_1 (G.K ψ'), sup_left_comm] at s; rw [exc] at val gen; rw [Nat.card_unique, Nat.cast_one] at j
  exact le_of_mul_le_mul_left (by linarith) (pos_of_mul_pos_right (r ▸ diag.mass_pos) H.width_pos.le)

omit [RegularDivisors L] [MovingDivisors c] [Graphs c] [PurePlaces c] [GraphHeights c] [GraphBoxes c] in
theorem exists_band_of_frame_of_isProfile (f : Frame c) (p : IsProfile ψ) (k : Continuous ψ) (m : mass ψ = f.k) : ∃ b : Band c, b.toFrame = f ∧ b.ψ = ψ :=
  let e := Set.Infinite.natEmbedding f.sitesᶜ fun h => Set.not_countable_univ (Set.union_compl_self f.sites ▸ (c.σ.countable.union f.countable).union h.countable)
  ⟨⟨f, ψ, p, k, m, e.trans (.subtype _), (e · |>.2)⟩, rfl, rfl⟩

def HasTriangle (F : Factor c.square) : Prop := ∀ ⦃δ θ ψ z φ⦄, Triangle c δ θ ψ → IsProfile φ → Continuous φ → φ ≤ Z.pullback z θ → 0 < mass φ → mass φ ≤ F.width →
  ∀ (G : Factor c.square) ⦃α V X⦄, Disjoint G.sites F.sites → Thin δ z α → c.C V → On F.sitesᶜ V → c.Alg X → On F.sitesᶜ X → G.K α ≤ X →
    (1 - rk (F.K φ)) * exc V X ≤ exc V (F.Γ X ⊔ G.K ψ ⊔ F.K φ)

theorem hasTriangle (f : Frame c) : HasTriangle f.factor := fun δ θ ψ z φ h p k low pos (l : _ ≤ (f.k : ℝ)) G α V X d thin v off x off' sub => by
  obtain ⟨b, rfl, e⟩ := exists_band_of_frame_of_isProfile f (p.smul (div_pos f.pos pos).le) (k.const_smul _) (by simp [pos.ne'])
  have le : φ ≤ b.ψ := e ▸ fun σ => le_mul_of_one_le_left (p.1 σ) ((one_le_div pos).2 l)
  have := h b G d thin IsOpenProfile.zero.profile p p.1 le (by rwa [sub_zero])
  rw [b.K_zero, inf_top_eq] at this
  replace x : Off b.toFrame X := ⟨x, off'⟩; have y : Off b.toFrame V := ⟨c.alg_of_const v, off⟩
  grw [b.jets.mono (b.closure_good ⟨G.alg_K _, On.mono (G.on_K _) d.subset_compl_right⟩) (b.closure_good x) sub] at this
  refine le_trans (le_of_eq ?_) (excess_mono₃ le_rfl (sup_le (sup_le (le_sup_of_le_left (Γ_le_jets b x)) this) le_sup_right))
  have r {X : L.Sub Unit} (x : Off b.toFrame X) : rk (b.jets X ⊔ b.K φ) = (1 - rk (b.K φ)) * rk X + rk (b.K φ) := by
    have := b.rk_jets_inf x p le
    rw [pow_unit] at this; linarith [rk_sup_add_inf (b.jets X) (b.K φ), b.jets.rk_eq (b.closure_good x)]
  have := r (Class.sup _ y x)
  rw [b.jets.map_sup (b.closure_good y) (b.closure_good x), b.jets_const v off, sup_assoc] at this
  rw [exc, exc, this, r x, add_sub_add_right_eq_sub, mul_sub]; rfl

variable (c) in
theorem exists_triangle (s : S.Countable) {n : ℕ} (p : 0 < n) : ∃ F : Factor c.square, F.width = n ∧ Disjoint S F.sites ∧ HasTriangle F := by
  obtain ⟨f, rfl, -⟩ := exists_frame c p Set.countable_empty
  obtain ⟨g, -, d⟩ := exists_copy Set.countable_empty f.factor.countable s (by simp)
  refine ⟨f.factor.copy g, rfl, d, fun δ θ ψ z φ t p k low pos l G α V X d thin v a x b sub => ?_⟩
  have h := hasTriangle f t p k low pos l
  obtain ⟨⟨V, rfl⟩, X, rfl⟩ : (∃ U, perm g U = V) ∧ ∃ U, perm g U = X := ⟨⟨perm g⁻¹ V, by simp⟩, perm g⁻¹ X, by simp⟩
  have off {X : L.Sub Unit} : On (g '' f.factor.sites)ᶜ (perm g X) ↔ On f.factor.sitesᶜ X := by rw [← Set.image_compl_eq g.bijective, on_image_perm]
  have := h (G.copy g⁻¹) (Set.disjoint_left.2 fun _ ⟨s, m, e⟩ k => Set.disjoint_left.1 d m ⟨_, k, by simp [← e]⟩) thin (c.const_perm.1 v) (off.1 a) (c.alg_perm.1 x) (off.1 b)
    (((perm g⁻¹).mono sub).trans_eq (perm_inv_perm ..))
  rw [← (perm g).excess_hom_eq V (_ ⊔ _)] at this
  simpa [(f.factor.copy_spec g).K, (f.factor.copy_spec g).Γ, (G.copy_spec g⁻¹).K] using this

end FormsAsCovers.Summit.Prime
