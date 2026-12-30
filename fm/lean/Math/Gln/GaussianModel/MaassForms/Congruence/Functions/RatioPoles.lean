import Gln.GaussianModel.MaassForms.Congruence.Functions.Poles
import Gln.GaussianModel.MaassForms.Curve.Frames.MovingZeros
noncomputable section
namespace Maass.Congruence
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Factor Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {ι κ : Type} [Finite ι] [Finite κ] {E E' : Divisor G P} {δ δ' η : ℝ} {T : Frame Ω G P} {A B M M' N X : Ω.Sub Unit} {Y : Ω.Sub κ}

variable (v) in
structure Zeros (E : Divisor G P) (Y : Ω.Sub κ) (A : Ω.Sub Unit) (δ : ℝ) : Prop where
  div : v.Div E
  out : ∃ N δ', Vanishes v E N A δ' ∧ Nat.card κ * δ' + E.mass * exc Y (N.pow κ) ≤ δ

theorem Zeros.late (h : Zeros v E Y A δ) (d : v.Div E') (a : v.field A) (b : v.const B) (l : A ≤ B) (y : Y ≤ B.pow κ) (p : 0 < η) :
    ∀ᶠ T in late v.toGround, exc (Y ⊓ (T.K E').pow κ) ((v.Γ T A ⊔ B ⊓ T.K (E' + E)).pow κ) ≤ T.unit * (δ + η) := by
  obtain ⟨-, N, δ', h, small⟩ := h
  have : ∀ᶠ T in Factor.late v.toGround, exc (Y ⊓ (T.K 0).pow κ) ((v.Γ T A ⊔ T.K E).pow κ) ≤ T.unit * (δ + η) := by
    obtain ⟨η, p, q⟩ := exists_pos_mul_lt p (Nat.card κ)
    filter_upwards [h η p, eventually_on_compl_sites Y, eventually_on_compl_sites (N.pow κ)] with T h o o'
    have j := T.jets_triangle o o' E (Y ⊓ (T.K 0).pow κ)
    rw [Frame.jets, Frame.jets, (excess_eq_zero₂ (b := T.mark E Y)).2 le_sup_right, zero_div, zero_add, div_le_iff₀ T.unit_pos] at j
    have k : exc (T.mark E (N.pow κ)) ((v.Γ T A ⊔ T.K E).pow κ) ≤ Nat.card κ * (T.unit * (δ' + η)) := by
      refine (excess_sup_le₂ ..).trans ?_
      rw [excess_eq_zero₂.2 (pow_mono le_sup_right), zero_add, ← pow_inf, excess_pow]; gcongr
    refine (excess_triangle₄ ..).trans ((add_le_add j k).trans ?_)
    linarith [mul_le_mul_of_nonneg_left (add_le_add small q.le) T.unit_pos.le]
  filter_upwards [(tendsto_frame_sub d).eventually this, eventually_mem_frames, eventually_dom_of_field a, eventually_on_compl_sites B] with T h m a o
  have g : v.Γ T A ≤ B := (v.Γ_mono T l).trans ((v.Γ_const m b o).trans_le inf_le_left)
  rw [inf_comm B, ← sup_inf_assoc_of_le _ g, pow_inf, excess_inf_right_of_le _ (inf_le_left.trans y)]
  exact (excess_mono₃ (by simp) (pow_mono (sup_le_sup_right ((v.Γ_sub m a d).trans_le inf_le_left) _))).trans h

theorem excess_image_eq (f : Ω.Map ι κ) (X : Ω.Sub ι) (Y) : exc (f.image X) Y = exc X (f.preimage Y) := by
  rw [excess_eq_rank_sub_rank_inf₂, ← f.image_inf_preimage, f.rk_image, f.rk_image, excess_eq_add_of_le X (f.preimage_mono (bot_le (a := Y))), add_sub_cancel_right]

theorem pole_ratio {e : Ω.Map Unit κ} {g : Ω.Map ι κ} {h : Ω.Map ι Unit} (ce : v.const.HasMap e) (cg : v.const.HasMap g) (f : v.field.HasMap h)
    (a : v.Subbundle₃ A) (b : v.const B) (l : A ≤ B) (one : Nat.card κ * exc B A = 1) (le : e.range ≤ B.pow κ) (lg : g.range ≤ B.pow κ)
    (inj : e.preimage (A.pow κ) = ⊥) (rel : ∀ x, g x - e (h x) ∈ A.pow κ) (z : Zeros v E e.range A δ) (z' : Zeros v E' g.range A δ') :
    Pole v h (signed E - signed E') (δ + δ' + Nat.card κ * v.ht A - E.mass) := by
  refine ⟨f, E, E', z.div, z'.div, rfl, fun η p => ?_⟩
  replace p : 0 < η / 3 := by positivity
  have fa := v.mem_field_of_bdl a
  have q : 0 < exc B A := pos_of_mul_pos_right (one ▸ one_pos) (Nat.cast_nonneg _)
  filter_upwards [z.late z'.div fa b l le p, z'.late z.div fa b l lg p, eventually_abs_excess_sections_sub_le b a (z.div.add z'.div) (mul_pos p q), eventually_mem_frames, eventually_dom_of_field fa, eventually_on_compl_sites e.graph,
    eventually_on_compl_sites g.graph, eventually_on_compl_sites (g.copair (-e)).graph, tendsto_frameWidth_atTop.eventually_ge_atTop E'.mass] with T z z' r m d oe og o w
  rw [add_comm E'] at z
  rw [inf_of_le_left l] at r
  have s {ι : Type} [Finite ι] {f : Ω.Map ι κ} (c : v.const.HasMap f) (o : On T.sitesᶜ f.graph) :=
    v.Γ_pow (ι := κ) m d ▸ Anchored.sections_preimage m c o (X := A.pow κ) (by in_class)
  have im {ι : Type} [Finite ι] {f : Ω.Map ι κ} (o : On T.sitesᶜ f.graph) (E) : f.image ((T.K E).pow ι) ≤ f.range ⊓ (T.K E).pow κ :=
    le_inf (f.image_mono le_top) (Lin.Map.image_le_iff.2 (Anchored.pow_le_preimage (On.indep o (T.on_K E) disjoint_compl_left)))
  replace z := (excess_mono₃ (im oe E') le_rfl).trans z
  replace z' := (excess_mono₃ (im og E) le_rfl).trans z'
  have ev : exc ((v.Γ T A ⊔ B ⊓ T.K (E + E')).pow κ) ((v.Γ T A).pow κ) ≤ Nat.card κ * exc (B ⊓ T.K (E + E')) (v.Γ T A) := by
    rw [excess_pow]; gcongr _ * ?_; simpa using excess_sup_le₂ (v.Γ T A) (B ⊓ T.K (E + E')) (v.Γ T A)
  have ub := le_of_abs_le r
  generalize (v.Γ T A ⊔ B ⊓ T.K (E + E')).pow κ = V at z z' ev
  generalize (v.Γ T A).pow κ = Z at s ev
  have full : exc (e.image ((T.K E').pow Unit)) Z = T.unit * (T.width - E'.mass) := by
    have := s ce oe
    rw [inj, v.Γ_const m (by in_class) (by in_class), bot_inf_eq] at this
    rw [excess_image_eq, excess_eq_rank_sub_rank_inf₂, inf_comm, le_bot_iff.1 ((inf_le_inf_left _ (pow_mono (T.K_le E'))).trans this.ge)]
    simpa using T.rk_K_of_le w
  have k : g.preimage (e.image ((T.K E').pow Unit) ⊔ Z) ⊓ (T.K E).pow ι ≤ (v.Γ T h.graph).relSymm.relImage ((T.K E').pow Unit) := by
    intro x
    rintro ⟨mx, kx⟩
    obtain ⟨_, my, c, mc, eq⟩ := mem_sup.1 (Lin.Map.mem_preimage.1 mx)
    obtain ⟨y, ky, rfl⟩ := Lin.Map.mem_image.1 my
    replace kx : x ∈ (T.K E).pow ι := kx
    simp only [mem_relImage, rel_relSymm]
    refine ⟨y, ky, v.Γ_mono T (A := (g.copair (-e)).preimage (A.pow κ)) (fun u mu => ?_) ?_⟩
    · rw [Lin.Map.mem_graph, ← sub_eq_zero, ← Lin.Sub.mem_bot, ← inj, Lin.Map.mem_preimage, map_sub]
      convert sub_mem (Lin.Map.mem_preimage.1 mu) (rel fun i => u (.inl i)) using 1; simp; abel
    · rw [s (cg.copair ce.neg) o, mem_inf, Lin.Map.mem_preimage]
      refine ⟨by simpa [← eq] using mc, ?_⟩
      simp at kx ky ⊢
      exact ⟨fun i => T.K_le E (kx i), fun _ => T.K_le E' ky⟩
  refine (excess_mono₃ le_rfl k).trans ?_
  rw [excess_inf_right_of_le _ le_rfl, ← excess_image_eq]
  generalize e.image ((T.K E').pow Unit) = Y at z full
  have e₁ := excess_sup_left₃ V Y Z
  rw [sup_comm V, excess_sup_left₃] at e₁
  rw [Divisor.mass_add] at ub
  linarith [excess_triangle₄ (g.image ((T.K E).pow ι)) V (Y ⊔ Z), excess_mono₃ (le_refl Y) (le_sup_left : V ≤ V ⊔ Z),
    mul_le_mul_of_nonneg_left ub (Nat.cast_nonneg (Nat.card κ)), congrArg (T.unit * (T.width - (E.mass + E'.mass) + η / 3) * ·) one]

theorem vanishes_box {α : Profile G} (h : Vanishes v E (T.K E) (T.K (α.about v.pt)) δ) (m : T ∈ v.frames) (d : v.Div E) (c : v.const M) (c' : v.const M')
    (l : M' ≤ M) (o : On T.sitesᶜ M) (o' : On T.sitesᶜ M') (x : X ≤ (T.K E ⊔ M') ⊓ (T.K 0 ⊓ M)) :
    Vanishes v E X ((T.K (α.about v.pt) ⊔ M') ⊓ (T.K 0 ⊓ M)) (δ * exc M M') := by
  rw [ker_times (by apart), inf_of_le_left (T.K_le _), inf_of_le_left l] at x ⊢
  exact (((h.times (v.const_K m d) c (v.field_K m α) (v.const_iff.1 c').1 l d (by apart)).mono le_rfl le_rfl
    (sup_le_sup_left (inf_le_inf_right _ (T.K_le _)) _) le_rfl).sup_const (v.const.inf (v.const_K_zero m) c') le_sup_right).mono le_rfl x le_rfl le_rfl

theorem ht_box (m : T ∈ v.frames) (α : Profile G) (c : v.const M) (c' : v.const M') (l : M' ≤ M) (o : On T.sitesᶜ M) (o' : On T.sitesᶜ M') :
    v.ht ((T.K (α.about v.pt) ⊔ M') ⊓ (T.K 0 ⊓ M)) ≤ v.ht (T.K (α.about v.pt)) * exc M M' := by
  have k := v.const_iff.1 (v.const.inf (v.const_K_zero m) c')
  have h := v.ht_sup_inf (v.Subbundle₃.inf (v.subbundle_kernel m α) (v.const_iff.1 c).1) k.1
  have e {M} (c : v.const M) (o : On T.sitesᶜ M) := v.ht_inf_pow (v.subbundle_kernel m α) c (by apart)
  simp only [pow_unit] at e
  rw [k.2, inf_inf_inf_comm, inf_of_le_left (T.K_le _), inf_of_le_right l, e c o, e c' o'] at h
  rw [ker_times (by apart), inf_of_le_left (T.K_le _), inf_of_le_left l, excess_of_ge₂ l]; linarith

theorem thin_lowers_about (ψ : Profile G) (p : 0 < η) :
    ∀ᶠ α in thin G, ∀ (P : Type) [MulAction G P] [Points G P] (x : P), Frames.Lowers α η (ψ.about x) := by
  obtain ⟨δ, small, q⟩ := (((ψ.tendsto_mass_lower.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually_const_le
    (sub_lt_self _ p)).and self_mem_nhdsWithin).exists
  filter_upwards [ψ.thin_margin q, thin_le q] with α h low P _ _ x
  refine ⟨(ψ.lower δ).about x, Divisor.about_mono (fun g => by simp [ψ.nonneg g]) x, by simpa using small, fun u y a b => ?_⟩
  obtain ⟨g, c, rfl⟩ := Divisor.about_pos.1 b
  have k (φ : Profile G) (h : ∀ g, 0 < ψ.lower δ g → α u + ψ.lower δ g ≤ φ g) : α u + (ψ.lower δ).about x (g • x) ≤ φ.about x (g • x) := by
    have l : ψ.lower δ ≤ φ := fun g => (le_or_gt (ψ.lower δ g) 0).elim (·.trans (φ.nonneg g)) fun p => by linarith [h g p]
    obtain ⟨χ, rfl⟩ := exists_add_of_le l
    have := h g c
    rw [Divisor.about_add]; rw [Divisor.add_apply] at this ⊢
    linarith [Divisor.le_about χ g x]
  exact le_min (by rw [Divisor.about_apply_smul ψ]; exact k _ fun g p => by simpa using h u g a p)
    (k _ fun g p => by have := low u; rw [Divisor.lower_apply] at p ⊢; grind)

theorem vanishes_of_lowers {α : Profile G} (h : Frames.Lowers α η E) (m : T ∈ v.frames) (p : 0 < α.mass) (s : tsupport α ⊆ C.nhd)
    (w : E.mass + α.mass ≤ T.width) : Vanishes v E (T.K E) (T.K (α.about v.pt)) (T.unit * (η * α.mass + Frames.err C α)) := fun ε q => by
  filter_upwards [eventually_mem_frames, eventually_disjoint_sites T.countable, tendsto_frameWidth_atTop.eventually_ge_atTop (E.mass + α.mass)] with U u d l
  have k := (Frames.excess_bracket_move_le d.symm m.1 u.1 p s (F := 0) (F' := 0) h (by simpa) (by simpa)).1
  rw [zero_add, Frames.bracket, Frames.bracket] at k
  rw [v.Γ_K u m d]
  exact ((excess_mono₃ le_sup_left (sup_le (inf_le_right.trans le_sup_right) le_sup_left)).trans k).trans (by linarith [mul_pos U.unit_pos q])

end Maass.Congruence
