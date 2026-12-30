import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Basic
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.JetBundle.StackInclusions
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Entropy.JetInclusions

namespace SteinbergRankThree.FreeModuleBetweenJets
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Including

variable {Ω : Lin} [Tensor Ω] {A B M N Y Z L C : Ω.Sub Unit} {U₀ U V : Set Site} {ρ δ ε t : ℝ}

theorem excess_top_sup_of_compl (a : On U A) (b : On Uᶜ B) : exc ⊤ (A ⊔ B) = exc ⊤ A * exc ⊤ B := by
  simpa using excess_inf_sup_of_on_compl₂ (Class.top _) a (Class.top _) b

theorem excess_inf_eq_mul_rank₂ (y : On U Y) (a : On U A) (c : On Uᶜ C) : exc (Y ⊓ C) A = exc Y A * rk C := by
  simpa using excess_inf_sup_of_on_compl₂ y a c (Class.bot _)

theorem excess_le_one₂ (Y A : Ω.Sub Unit) : exc Y A ≤ 1 := (excess_le_rk₂ ..).trans (by simpa using rk_mono (le_top (a := Y)))

theorem excess_inf_of_le₆ (l : Y ≤ N) (A) : exc Y (A ⊓ N) = exc Y A := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_left_comm, inf_eq_left.2 l, inf_comm]

theorem excess_sup_of_le₅ (l : Z ≤ A) (Y) : exc (Y ⊔ Z) A = exc Y A := by rw [exc, exc, sup_assoc, sup_eq_right.2 l]

theorem between {f : Ω.Map Unit Unit} {S₀ S₁ S₂ : Ω.Sub Unit} (c : On V C) (o : On V f.graph) (y : On Vᶜ Y) (z : On Vᶜ Z) (s : On Vᶜ S₀)
    (i : Indep (f.image C) Y) (j : Indep S₁ Y) (l : C ≤ N) (l₀ : S₀ ≤ S₂) (l₁ : S₁ ≤ S₂) (h : exc ⊤ (f.image C ⊔ S₁) ≤ t) :
    exc Y (S₂ ⊔ Z) ≤ exc (Y ⊓ N) (L ⊔ Z) + t + exc L (f.preimage S₂) ∧
      exc (Y ⊓ N) (L ⊔ Z) ≤ exc Y (S₀ ⊔ Z) * rk C + 2 * t + exc L (f.preimage S₂) + (exc N L - exc ⊤ S₂) := by
  have le : f.image C ⊓ Y ≤ f.image (Y ⊓ C) := by
    have := map_inf_pow (X := C.comap .fst ⊓ f.graph) (Q := Y) (by sites) .snd
    rw [pow_unit] at this
    exact this.ge.trans (Lin.Sub.map_mono _ fun x m => ⟨⟨mem_comap.2 (by simpa using mem_pow.1 m.2 (.inl ())), m.1.1⟩, m.1.2⟩)
  have tight : exc Y (f.image (Y ⊓ C) ⊔ S₂) ≤ t := by
    have e := sup_inf_pow i j
    simp only [pow_unit] at e
    grw [← le, ← l₁, ← (inf_le_left : S₁ ⊓ Y ≤ _), ← e, ← h, ← excess_inf_right_le ⊤ _ Y, top_inf_eq]
  have keep {X} (x : On Vᶜ X) : X ≤ f.preimage X := le_preimage (On.indep_compl o x)
  constructor
  · have : f.preimage S₂ ⊔ Z ≤ f.preimage (S₂ ⊔ Z) := sup_le (f.preimage_mono le_sup_left) ((keep z).trans (f.preimage_mono le_sup_right))
    grw [excess_triangle₄ Y (f.image (Y ⊓ C) ⊔ S₂), tight, excess_sup_of_le₅ le_sup_left, excess_image_eq_excess_preimage₄, ← this, excess_triangle₄ _ (L ⊔ Z), excess_sup_right_le, l]
    linarith
  · have a : exc (Y ⊓ N) (Y ⊓ C ⊔ f.preimage S₂ ⊓ N) ≤ t := by
      rw [← sup_inf_assoc_of_le _ (inf_le_right.trans l), excess_inf_of_le₆ inf_le_right]
      have : f.preimage (f.image (Y ⊓ C) ⊔ S₂) ≤ Y ⊓ C ⊔ f.preimage S₂ := fun x m => by
        obtain ⟨_, a, b, m, e⟩ := Lin.Sub.mem_sup.1 (Lin.Map.mem_preimage.1 m)
        obtain ⟨z, n, rfl⟩ := Lin.Map.mem_image.1 a
        exact Lin.Sub.mem_sup.2 ⟨z, n, x - z, by simpa [← e], by simp⟩
      grw [← this, ← excess_image_eq_excess_preimage₄, f.gc.l_le (inf_le_left.trans (keep y) : Y ⊓ N ≤ _), tight]
    have b : exc (Y ⊓ C) (f.preimage S₂ ⊓ N ⊔ Z) ≤ exc Y (S₀ ⊔ Z) * rk C := by
      have e := sup_inf_pow (On.indep_compl c s).symm (On.indep_compl c z).symm
      simp only [pow_unit] at e
      rw [← excess_inf_eq_mul_rank₂ y (Class.sup _ s z) (by simpa), ← excess_inf_of_le₆ inf_le_right (S₀ ⊔ Z), e]
      exact excess_mono₃ le_rfl (sup_le_sup (inf_le_inf ((keep s).trans (f.preimage_mono l₀)) l) inf_le_left)
    have d : exc ⊤ S₂ ≤ t + exc N (f.preimage S₂) := by
      grw [excess_triangle₄ _ (f.image C ⊔ S₁), h, excess_sup_of_le₅ l₁, excess_image_eq_excess_preimage₄, l]
    have e : exc (f.preimage S₂ ⊓ N) L ≤ exc N L - exc N (f.preimage S₂) + exc L (f.preimage S₂) := by
      have := excess_inf_right_le L (f.preimage S₂) N
      simp only [excess_eq_rank_sub_rank_inf₂, inf_comm N] at this ⊢
      rw [show L ⊓ N ⊓ (f.preimage S₂ ⊓ N) = f.preimage S₂ ⊓ N ⊓ L by order] at this
      linarith
    grw [excess_triangle₄ _ (Y ⊓ C ⊔ f.preimage S₂ ⊓ N), a, excess_triangle₄ _ (f.preimage S₂ ⊓ N ⊔ Z), excess_sup_of_le₅ le_sup_left, b, excess_sup_right_le, e]
    linarith

theorem integral_div {g : ℝ → ℝ} (a : Antitone g) (z : ∀ τ ≥ 1, g τ = 0) (p : 0 < ρ) (l : ρ ≤ 1) : ∫ τ in 0..1, g (τ / ρ) = ρ * ∫ τ in 0..1, g τ := by
  have : ∫ τ in 1..1 / ρ, g τ = ∫ _ in 1..1 / ρ, 0 := intervalIntegral.integral_congr fun τ m => z τ (Set.uIcc_of_le (one_le_one_div p l) ▸ m).1
  rw [intervalIntegral.integral_comp_div _ p.ne', ← intervalIntegral.integral_add_adjacent_intervals (b := 1) a.intervalIntegrable a.intervalIntegrable, this]
  simp

theorem exists_generator [Complete Ω] {k : SubField Ω} (r : k.Rich) (a : old k A) (n : k N) (c : U.Countable) (oA : On Uᶜ A) (oN : On Uᶜ N) :
    ∃ C, k C ∧ On Uᶜ C ∧ C ≤ N ∧ N ≤ A ⊔ C ∧ rk C = exc N A := by
  obtain ⟨C, m, l, -, g, e⟩ := r.exists_compl_in a n
  obtain ⟨π, f, off⟩ := exists_perm_off_family (X := ![N, A]) c (by simp [Fin.forall_fin_succ, oA, oN]) fun _ : Unit => C
  obtain ⟨x, y⟩ : perm π N = N ∧ perm π A = A := ⟨f 0, f 1⟩
  exact ⟨_, k.perm_mem π m, off (), x ▸ (perm π).le_iff.2 l, by simpa [x, y] using (perm π).le_iff.2 (show N ≤ A ⊔ C by order), by simpa using e⟩

variable [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {T : Frame Ω G P} {E E' α ψ : Profile G}

theorem exists_fibre {u : Label Ω ℝ} (w : u.IsUniform) (k : u.In v.const.toClass) (o : u.In (On V)) (a : v.field A) (b : v.field M) (oA : On U₀ A)
    (oM : On U M) (d₀ : Disjoint U₀ U) (d : Disjoint (U₀ ∪ U) V) (d' : Disjoint T.sites (U₀ ∪ U ∪ V)) (m : T ∈ v.frames) (f : S.Fits T E')
    (g : S.Fits T α) (c : S.IsCell α.star) (e : S.IsCell E) (i : Margin α E E') (le : E ≤ E') (small : α.area ≤ E.area) :
    ∃ F, v.field F ∧ On (U ∪ V) F ∧ E.area * exc ⊤ F = α.area * exc ⊤ M ∧
      exc (v.jets T E (A ⊔ F)) (v.stack E u (T.K v.pt α ⊔ (A ⊔ M))) ≤ (v.acts α.star A A + (E'.area / E.area - 1)) * (T.unit * α.area * exc ⊤ M) := by
  have pos : 0 < α.area / E.area := div_pos (α.area_star ▸ c.pos) e.pos
  have one := (div_le_one e.pos).2 small
  have ratio := mul_div_cancel₀ α.area e.pos.ne'
  generalize α.area / E.area = ρ at *
  have st {X : Ω.Sub Unit} {R} (x : v.field X) (r : On R X) (s : R ⊆ Vᶜ) : ∃ F, u.HasIntegral (fun τ => v.shade α.star (τ / ρ) X) F ∧ v.field F ∧
      On (R ∪ V) F ∧ exc ⊤ F = ρ * exc ⊤ X ∧ exc A F ≤ ρ * v.acts α.star A X := by
    have h := u.hasIntegral_of_monotone (A := fun τ => v.shade α.star (τ / ρ) X) (fun _ _ l => v.monotone_shade c x (by gcongr))
      fun _ => o.off (v.on_shade c x (On.mono r s) _)
    have eq {Y} (y : On Vᶜ Y) := (w.exc_eq_intervalIntegral (Label.hasIntegral_on o y) h).trans (integral_div (g := fun τ => exc Y (v.shade α.star τ X))
      (fun _ _ l => excess_mono₃ le_rfl (v.monotone_shade c x l)) (fun τ l => by simp [v.shade_of_one_le c x l]) pos one)
    refine ⟨_, h, h.mem v.field.closed (fun _ => v.const_le (k _)) fun _ => v.field_shade c x _,
      h.mem (On.closed _) (fun _ => On.inr (o _)) fun _ => On.inl (v.on_shade c x r _), ?_, ?_⟩
    · have t := o.off (On.mono r s)
      rw [eq (Class.top _), ← w.exc_eq_intervalIntegral .top (v.hasIntegral_stack c x t), (v.isJets_stack c x w k t).excess_eq_of_const_of_le c x (Class.top _) le_top]
    · grw [eq (by sites), v.integral_excess_shade_le c x]
  have ab := Class.sup _ a b
  obtain ⟨F, h, x, oF, r, -⟩ := st b oM (by sites)
  obtain ⟨F', h', x', oF', r', near⟩ := st (R := U₀ ∪ U) ab (by sites) (by sites)
  have dom : v.dom T F' := ⟨x', by sites⟩
  have inc : v.jets T E' F' ≤ v.stack E u (T.K v.pt α ⊔ (A ⊔ M)) := by
    have y := Class.sup _ (v.field_K m α) ab
    refine w.le (v.hasIntegral_jets m f h' k (fun V => by sites [o V]) fun _ => ⟨v.field_shade c ab _, v.on_shade c ab (by sites) _⟩)
      (v.hasIntegral_stack e y (o.off (by sites [T.on_K v.pt α]))) fun τ t => ?_
    have := v.jets_shade_le (N := ⊤) (σ := min (τ / ρ) 1) (τ := τ) m f g c e i ⟨ab, by sites⟩ (Class.top _) (Class.top _) le_top
      ⟨le_min (div_pos t.1 pos).le zero_le_one, min_le_right ..⟩ (by
        have := α.area_nonneg
        grw [min_le_left, ← ratio, mul_assoc, mul_div_cancel₀ _ pos.ne'])
    rw [show v.shade α.star (min (τ / ρ) 1) (A ⊔ M) = v.shade α.star (τ / ρ) (A ⊔ M) by
      obtain l | l := le_total (τ / ρ) 1 <;> simp [l, v.shade_of_one_le c ab]] at this
    simp only [top_inf_eq, pow_unit] at this
    exact this.trans (v.shade_mono e (Class.inf _ (v.const_le (v.const_space m)) (Class.sup _ ab (v.field_K m α))) y (by order) le_rfl)
  have fit := f.mono le
  have grow : exc (v.jets T E F') (v.jets T E' F') = T.unit * (E'.area - E.area) * exc ⊤ F' := by
    rw [excess_of_ge₂ (by simp [v.jets_of_le m f dom le]), v.rk_jets m f dom, v.rk_jets m fit dom, excess_of_ge₂ le_top]
    have := S.rk_sub_rk_K f v.pt
    have := S.rk_sub_rk_K fit v.pt
    simp; linarith
  have mul := v.acts_mul c a (Class.top _) b oA oA (Class.top _) (by sites)
  simp only [pow_unit, inf_top_eq] at mul
  have := T.unit_pos
  have := e.pos
  have := sub_nonneg.2 (Divisor.area_mono le)
  refine ⟨F, x, oF, by rw [r, ← ratio, mul_assoc], ?_⟩
  grw [← inc, excess_triangle₄ _ (v.jets T E F'), grow, v.excess_jets_jets m fit ⟨Class.sup _ a x, by sites⟩ dom,
    excess_sup_of_le₅ (h.le h' fun _ => v.shade_mono c b ab le_sup_right le_rfl), near, mul, r', ← (le_sup_right : M ≤ A ⊔ M), ← ratio]
  exact le_of_eq (by field_simp)

noncomputable def cut (ψ : Profile G) (Z : ℝ → Ω.Sub Unit) (M Y : Ω.Sub Unit) : ℝ := ∫ τ in 0..1, exc Y (v.shade ψ τ M ⊔ Z τ)

def Holds (δ w : ℝ) (α : Profile G) (B : Ω.Sub Unit) : Prop :=
  ∃ T ∈ v.frames, w ≤ T.width ∧ exc ⊤ B ≤ T.unit * α.area ∧ Into v.const δ (v.pad T α) (sys ⊤ B)

theorem Holds.exists_map {v : S.Var} {w} (h : Holds v δ w α B) (e : S.IsCell α) (l : S.bound * α.peak ≤ w) (b : v.field B) (p : 0 < δ) (u : U.Countable)
    (o : On Uᶜ B) : ∃ T ∈ v.frames, ∃ (Q C : _) (f : Ω.Map Unit Unit), w ≤ T.width ∧ (v.const Q ∧ v.const C ∧ v.const f.graph) ∧
      (T.sites ⊆ Uᶜ ∧ On (T.sites ∪ U)ᶜ Q ∧ On Uᶜ C ∧ On Uᶜ f.graph) ∧ rk Q * (T.unit * α.area) = exc ⊤ B ∧ rk C = exc ⊤ B ∧ C ≤ T.space ⊓ Q ∧
        f.image C ⊔ B = ⊤ ∧ exc (T.K v.pt α ⊓ Q) (f.preimage B) ≤ 3 * δ * exc ⊤ B := by
  obtain ⟨T, m, wide, size, into, d⟩ : ∃ T ∈ v.frames, w ≤ T.width ∧ exc ⊤ B ≤ T.unit * α.area ∧
      Into v.const δ (v.pad T α) (sys ⊤ B) ∧ Disjoint T.sites U := by
    obtain ⟨T, m, a, b, c⟩ := h
    obtain ⟨g, d, -⟩ := Frame.exists_moves u fun _ : Unit => T
    exact ⟨_, v.move_mem m (g ()), a, b, by rwa [v.pad_move], d ()⟩
  have fit : S.Fits T α := ⟨v.subset m, e.small, l.trans wide⟩
  have oT := T.on_space
  have oK := T.on_K v.pt α
  have unit := mul_pos T.unit_pos e.pos
  have pos : 0 < exc ⊤ B := by simpa using into.rank_pos_iff.1 (by rwa [v.rank_pad fit])
  obtain ⟨Q, q, oQ, rQ⟩ := v.rich.ample.exists_rk (T.countable.union u) (div_pos pos unit).le ((div_le_one unit).2 size)
  rw [← into_mul_const_left q (Copying.rk_pos.1 (rQ ▸ div_pos pos unit)), Surface.Var.pad, ← sys_inf oT oK (by sites)] at into
  rw [eq_div_iff unit.ne'] at rQ
  have eq : exc (T.space ⊓ Q) (T.K v.pt α) = exc ⊤ B := by rw [excess_inf_eq_mul_rank₂ oT oK (by sites), S.exc_K fit, ← rQ, mul_comm]
  have tq := Class.inf _ (v.const_space m) q
  obtain ⟨f, hf, of, -, onto, rank, err⟩ := into.exists_onto (δ := 3 * δ) v.rich (v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const)
    (Sys.over_sys.2 ⟨tq, v.field_K m α, eq ▸ pos⟩) (Sys.over_sys.2 ⟨Class.top _, b, pos⟩) eq (by linarith) u ⟨by sites, by sites, Class.top _, o⟩
  obtain ⟨C, hC, oC, le, gen, rC⟩ := exists_generator v.rich (v.field_le_overfield_const (Class.HasMap.preimage (v.const_le hf) b)) tq u
    (Class.HasMap.preimage of o) (by sites)
  exact ⟨T, m, Q, C, f, wide, ⟨q, hC, hf⟩, ⟨d.subset_compl_right, oQ, oC, of⟩, rQ, by rw [rC, rank, eq], le,
    top_unique (onto.trans (sup_le (f.gc.l_le (gen.trans (sup_le (f.preimage_mono le_sup_right) (f.gc.le_u le_sup_left)))) le_sup_right)),
    eq ▸ ((excess_mono₃ (by have := T.K_le v.pt α; order) inf_le_right).trans (excess_le_dist₂ ..)).trans err⟩

theorem excess_stack_preimage_le {u : Label Ω ℝ} {f : Ω.Map Unit Unit} {K Q : Ω.Sub Unit} (w : u.IsUniform) (o : u.In (On U)) (off : u.Off M) (e : S.IsCell ψ)
    (k : v.field K) (x : v.field M) (b : v.field B) (q : v.const Q) (c : v.const f.graph) (oM : On U M) (oK : On Uᶜ K) (oQ : On Uᶜ Q) (oB : On Uᶜ B)
    (of : On Uᶜ f.graph) (i : Indep K Q) :
    exc (v.stack ψ u (K ⊔ M) ⊓ Q) (f.preimage (v.stack ψ u (B ⊔ M))) ≤ exc (K ⊓ Q) (f.preimage B) * exc ⊤ M := by
  have y : v.field (K ⊔ M) := Class.sup _ k x
  have y' : v.field ((K ⊔ M) ⊓ Q) := Class.inf _ y (v.const_le q)
  have z : u.Off (K ⊔ M) := Class.sup _ (o.off oK) off
  have z' : u.Off ((K ⊔ M) ⊓ Q) := Class.inf _ z (o.off oQ)
  have split := sup_inf_pow i (On.indep_compl oM oQ)
  simp only [pow_unit] at split
  grw [w.eq ((v.hasIntegral_stack e y z).inf (Label.hasIntegral_on o oQ)) (v.hasIntegral_stack e y' z')
      fun τ t => by simpa using (v.shade_inf_pow e y q (by sites) t.2).symm, ← excess_image_eq_excess_preimage₄,
    Surface.Var.JetsInto.excess_image_stack_le e y' (Class.sup _ b x) c w z' (Class.sup _ (o.off oB) off) (o.off of), excess_image_eq_excess_preimage₄,
    preimage_sup (On.indep_compl oM of).symm (On.indep_compl oM oB).symm, split, excess_sup_of_le₅ (inf_le_left.trans le_sup_right), mul_comm,
    ← excess_inf_sup_of_on_compl₂ (Class.top _) oM (Class.inf _ oK oQ) (Class.HasMap.preimage of oB), top_inf_eq, sup_comm]

theorem excess_free {F Q : Ω.Sub Unit} (m : T ∈ v.frames) (f : S.Fits T ψ) (e : S.IsCell ψ) (a : v.field A) (b : v.field F) (c : v.const Z)
    (oY : On U₀ Y) (oA : On U₀ A) (oF : On U F) (oZ : On U Z) (d : Disjoint U₀ U) (t : T.sites ⊆ (U₀ ∪ U)ᶜ) (q : On (T.sites ∪ (U₀ ∪ U))ᶜ Q) :
    exc (Y ⊓ (T.space ⊓ Q)) (v.jets T ψ (A ⊔ F) ⊓ Q ⊔ Z) = rk Q * T.unit * (ψ.area * exc ⊤ (F ⊔ Z)) * v.acts ψ Y A := by
  rw [Set.subset_compl_comm] at t
  have o : On (U₀ ∪ U) (A ⊔ F) := Class.sup _ (On.inl oA) (On.inr oF)
  have dom : v.dom T (A ⊔ F) := ⟨Class.sup _ a b, On.mono o t⟩
  have dD : v.dom T Z := ⟨v.const_le c, On.mono (On.inr oZ) t⟩
  have oJ := v.on_jets m f dom o
  have oD : On (T.sites ∪ (U₀ ∪ U)) Z := On.inr (On.inr oZ)
  have mul := v.acts_mul e a (Class.top _) (Class.sup _ b dD.1) oY oA (Class.top _) (On.mono (Class.sup _ oF oZ) d.subset_compl_left)
  rw [pow_unit, pow_unit, inf_top_eq, ← sup_assoc, v.acts_eq m f (Class.sup _ dom dD) (On.mono (On.inl oY) t), div_eq_iff (mul_pos T.unit_pos e.pos).ne',
    v.jets_sup m f dom dD, v.jets_const m f c dD.2, Frame.mark, ← sup_assoc, sup_eq_left.2 (v.K_le_jets T ψ (A ⊔ F)), pow_unit,
    ← sup_inf_assoc_of_le _ (by simpa using v.jets_le T ψ (A ⊔ F)), excess_inf_of_le₆ inf_le_right] at mul
  have split := sup_inf_pow (On.indep_compl oJ q) (On.indep_compl oD q)
  simp only [pow_unit] at split
  rw [← inf_assoc, ← excess_inf_of_le₆ inf_le_right, sup_inf_assoc_of_le _ inf_le_right, ← split, excess_inf_of_le₆ inf_le_right,
    excess_inf_eq_mul_rank₂ (Class.inf _ (On.inr (On.inl oY)) (On.inl T.on_space)) (Class.sup _ oJ oD) q, mul]
  ring

structure Step (δ : ℝ) (ψ : Profile G) (U₀ U : Set Site) (Z : ℝ → Ω.Sub Unit) (B M : Ω.Sub Unit) : Prop where
  countable : (U₀ ∪ U).Countable
  disjoint : Disjoint U₀ U
  mem : v.field B ∧ v.field M
  on : On (U₀ ∪ U)ᶜ B ∧ On U M
  flag : Monotone Z ∧ ∀ τ, v.const (Z τ) ∧ On U (Z τ)
  tight {C : Ω.Sub Unit} : v.const C → On Uᶜ C → C ⊔ B = ⊤ → ∫ τ in 0..1, exc ⊤ (C ⊔ v.shade ψ τ (B ⊔ M)) ≤ δ * exc ⊤ (B ⊔ M)

theorem thin_between (u : S.nhd ∈ 𝓝ˢ (tsupport ψ)) (n : ψ ≠ 0) (a : v.field A) (oA : On U₀ A) (p : 0 < δ) : ∀ᶠ α in thin G, ∀ {U Z B M},
    Holds v δ (S.bound * (2 * ψ.peak)) α B → Step v δ ψ U₀ U Z B M → ∃ q, ∀ Y, On U₀ Y →
      cut v ψ Z (A ⊔ (B ⊔ M)) Y ≤ q * v.acts ψ Y A + 7 * δ * exc ⊤ (B ⊔ M) ∧
        q * v.acts ψ Y A ≤ cut v ψ Z (A ⊔ M) Y * exc ⊤ B + 7 * δ * exc ⊤ (B ⊔ M) := by
  have e : S.IsCell ψ := ⟨subset_of_mem_nhdsSet u, n⟩
  have k := Divisor.peak_pos.2 n
  obtain ⟨φ, i, small, peak, area⟩ := ψ.exists_outside u (lt_min k (mul_pos p e.pos))
  grw [min_le_left] at peak
  grw [min_le_right] at area
  replace area : φ.area / ψ.area - 1 ≤ δ := by rw [sub_le_iff_le_add, div_le_iff₀ e.pos]; linarith
  filter_upwards [i.margin_left, S.thin_isCell, tendsto_star_thin.eventually (S.thin_isCell.and ((v.tendsto_acts_thin a).eventually_le_const p)),
    (tendsto_peak_thin (G := G)).eventually_le_const k, (tendsto_area_thin (G := G)).eventually_le_const e.pos]
    with α g c ⟨c', still⟩ low tiny U Z B M h ⟨cnt, d₀, ⟨b, x⟩, ⟨oB, oM⟩, ⟨mono, z⟩, tight⟩
  obtain ⟨V, cV, oV, -⟩ := Sys.exists_sites B B
  obtain ⟨u, R, w, k, r, d, o⟩ := IsEnergyMinimisingPair.exists_label v.rich (cnt.union cV)
  have prod : exc ⊤ (B ⊔ M) = exc ⊤ B * exc ⊤ M := excess_top_sup_of_compl oB (by sites)
  replace oB : On (U₀ ∪ U ∪ R)ᶜ B := by sites
  replace d := d.mono_left Set.subset_union_left
  have x₀ : v.field (A ⊔ M) := Class.sup _ a x
  have x₁ : v.field (B ⊔ M) := Class.sup _ b x
  have x₂ : v.field (A ⊔ (B ⊔ M)) := Class.sup _ a x₁
  have u₀ := o.off (X := A ⊔ M) (by sites)
  have u₁ := o.off (X := B ⊔ M) (by sites)
  have u₂ := o.off (X := A ⊔ (B ⊔ M)) (by sites)
  have oU : u.In (On (U₀ ∪ U ∪ R)) := fun _ => On.inr (o _)
  have o₀ : On (U₀ ∪ U ∪ R) (A ⊔ M) := by sites
  have d₁ := d.mono_left Set.subset_union_left
  have o₁ := v.on_stack e x₁ u₁ (fun _ => On.mono (o _) d₁.subset_compl_left) (by sites)
  have h₀ := v.hasIntegral_stack e x₀ u₀
  have h₁ := v.hasIntegral_stack e x₁ u₁
  have h₂ := v.hasIntegral_stack e x₂ u₂
  have := S.bound_pos
  obtain ⟨T, m, Q, C, f, wide, ⟨q, hC, hf⟩, ⟨oT, oQ, oC, of⟩, rQ, rC, le, gen, err⟩ := h.exists_map c (by gcongr; linarith) b p (cnt.union r) oB
  have fits {E : Profile G} (e : tsupport E ⊆ S.nhd) (l : E.peak ≤ 2 * ψ.peak) : S.Fits T E :=
    ⟨v.subset m, e, (mul_le_mul_of_nonneg_left l S.bound_pos.le).trans wide⟩
  have fit := fits small (by linarith)
  obtain ⟨F, hF, oF, rF, near⟩ := exists_fibre v w k o a x oA oM d₀ d (Set.subset_compl_iff_disjoint_right.1 oT) m fit (fits c.small (by linarith)) c' e g i.le tiny
  have unit := mul_pos T.unit_pos c.pos
  have := exc_nonneg ⊤ M
  grw [still, area] at near
  have oG : On (U₀ ∪ U ∪ R)ᶜ (f.image C) := Class.HasMap.image of oC
  replace tight := tight (Class.HasMap.image hf hC) (On.mono oG (Set.compl_subset_compl.2 fun _ h => .inl (.inr h))) gen
  rw [← w.exc_eq_intervalIntegral .top ((Label.hasIntegral_on oU oG).sup h₁)] at tight
  have hZ := u.hasIntegral_of_monotone mono fun τ => o.off_of_disjoint d (On.inr (z τ).2)
  have oZ : On (U ∪ R) (u.integral Z) := hZ.mem (On.closed _) (fun _ => On.inr (o _)) fun τ => On.inl (z τ).2
  have assoc := Set.union_assoc U₀ U R
  have oK := T.on_K v.pt α
  have maps : exc (v.jets T ψ (A ⊔ F) ⊓ Q) (f.preimage (v.stack ψ u (A ⊔ (B ⊔ M)))) ≤ 5 * δ * exc ⊤ (B ⊔ M) := by
    have oS := v.on_stack e (Class.sup _ (v.field_K m α) x₀) (Class.sup _ (oU.off (On.mono oK oT)) u₀) (fun _ => On.inr (oU _))
      (Class.sup _ (On.inl oK) (On.inr o₀))
    have oF : On (U₀ ∪ U ∪ R) (A ⊔ F) := assoc ▸ Class.sup _ (On.inl oA) (On.inr oF)
    have oJ := v.on_jets m (fit.mono i.le) ⟨Class.sup _ a hF, On.mono oF (Set.subset_compl_comm.1 oT)⟩ oF
    have := exc_nonneg ⊤ B
    have := rk_nonneg Q
    have := exc_nonneg ⊤ (A ⊔ M)
    grw [excess_triangle₄ _ (v.stack ψ u (T.K v.pt α ⊔ (A ⊔ M)) ⊓ Q), excess_inf_of_le₆ inf_le_right, excess_inf_eq_mul_rank₂ oJ oS oQ, near, sup_left_comm A,
      excess_stack_preimage_le v w oU u₀ e (v.field_K m α) x₀ b q hf o₀ (On.mono oK oT) (On.mono oQ (Set.compl_subset_compl.2 Set.subset_union_right)) oB of
        (On.indep_compl (On.inl oK) oQ), err, ← (le_sup_right : M ≤ A ⊔ M), prod, ← rQ]
    linarith
  have free {Y D} (y : On U₀ Y) (c : v.const D) (d : On (U ∪ R) D) :=
    excess_free v m (fit.mono i.le) e a hF c y oA oF d (d₀.union_right d₁) (assoc ▸ oT) (assoc ▸ oQ)
  have all := free (Class.top _) (Class.bot _) (Class.bot _)
  simp only [top_inf_eq, sup_bot_eq, rF, v.acts_const_left e a (Class.top _)] at all
  refine ⟨rk Q * T.unit * (ψ.area * exc ⊤ (F ⊔ u.integral Z)), fun Y y => ?_⟩
  have oY : On (U₀ ∪ U ∪ R) Y := On.inl (On.inl y)
  have cc {X : Ω.Sub Unit} (h : On (U₀ ∪ U ∪ R) X) : On (U₀ ∪ U ∪ R)ᶜᶜ X := by rwa [compl_compl]
  have key := between (L := v.jets T ψ (A ⊔ F) ⊓ Q) oC of (cc oY) (cc (assoc ▸ On.inr oZ)) (cc (v.on_stack e x₀ u₀ oU o₀)) (On.indep_compl oY oG).symm
    (On.indep_compl y o₁).symm le (h₀.le h₂ fun _ => v.shade_mono e x₀ x₂ (sup_le_sup_left le_sup_right _) le_rfl)
    (h₁.le h₂ fun _ => v.shade_mono e x₁ x₂ le_sup_right le_rfl) tight
  have hY := Label.hasIntegral_const (o.off_of_disjoint d₁ y)
  rw [free y (hZ.mem v.const.closed k fun τ => (z τ).1) oZ, all, (v.isJets_stack e x₂ w k u₂).excess_eq_of_const_of_le e x₂ (Class.top _) le_top, rC,
    excess_top_sup_of_compl oA (Class.sup _ (On.mono oB (Set.compl_subset_compl.2 fun _ h => .inl (.inl h))) (On.mono oM d₀.subset_compl_left))] at key
  rw [cut, cut, ← w.exc_eq_intervalIntegral hY (h₂.sup hZ), ← w.exc_eq_intervalIntegral hY (h₀.sup hZ)]
  have pos := mul_nonneg p.le (exc_nonneg ⊤ (B ⊔ M))
  have eq := congrArg (exc ⊤ A * ·) (rQ ▸ prod)
  constructor <;> linarith only [key.1, key.2, maps, pos, eq]

end SteinbergRankThree.FreeModuleBetweenJets
