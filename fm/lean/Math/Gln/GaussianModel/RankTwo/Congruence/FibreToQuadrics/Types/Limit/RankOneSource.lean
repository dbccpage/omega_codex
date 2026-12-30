import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.Limit.LatticeCopies

noncomputable section
namespace RankTwoForms.Congruence.Limit
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Lin.Sub Filter Descent

variable {k K : Lin} {ι κ P P' : Type} [Finite ι] [Finite κ] {T U R : Set Site} {θ θ₀ ρ : ℝ} {n : ℕ}

theorem exists_room (c : T.Countable) : ∃ U : Set Site, U.Countable ∧ T ⊆ U ∧ ∀ R : Set Site, R.Countable → ∃ g : Equiv.Perm Site, (∀ s ∈ T, g s = s) ∧ g '' R ⊆ U := by
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ c
  refine ⟨T ∪ .range u, c.union (Set.countable_range u), Set.subset_union_left, fun R t => ?_⟩
  obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 t
  obtain ⟨h, e⟩ := Site.exists_extend t (inj.comp_injOn i)
  obtain ⟨g, a, b⟩ := Site.exists_glue₂ c (t.mono (Set.sdiff_subset (t := T))) 1 h Set.disjoint_sdiff_right (by simp [Set.disjoint_right, -Set.mem_image_equiv]; grind)
  exact ⟨g, a, by rintro _ ⟨s, m, rfl⟩; by_cases s ∈ T <;> simp_all⟩

variable (ι) in
def copies (g : K.Map Unit κ) : K.Map ι (ι × κ) := (g.right ι).comp (.ofMat (.pull Prod.fst))

@[simp] theorem copies_apply (g : K.Map Unit κ) (x) : copies ι g x = fun p => g (fun _ => x p.1) p.2 := by simp [copies]

theorem preimage_copies (g : K.Map Unit κ) (X) : (copies ι g).preimage (pow _ X) = (g.preimage (X.pow κ)).pow ι := by ext; simp

variable [Tensor k] [Tensor K] (y : Galois.Point k K)

omit [Tensor k] in
theorem graph_copies (g : k.Map Unit κ) : (copies ι g).graph = inter fun a : ι => g.graph.comap (.pull (Sum.map (fun _ => a) (a, ·))) := by
  ext; simp [Lin.Map.mem_graph, funext_iff, Function.comp_def]

theorem on_copies {g : k.Map Unit κ} (o : On T g.graph) : On T (copies ι g).graph := graph_copies (ι := ι) g ▸ Class.inter _ fun _ => Class.comap _ o

theorem point_copies {g : k.Map Unit κ} {g' : K.Map Unit κ} (e : y g.graph = g'.graph) : y (copies ι g).graph = (copies ι g').graph := by
  have h {L : Lin} (g : L.Map Unit κ) {u} : u ∈ (copies ι g).graph ↔ ∀ a, u ∈ g.graph.comap (.pull (Sum.map (fun _ => a) (a, ·))) := by rw [graph_copies, mem_inter]
  exact y.eq_of_le (fun u m => (h _).2 fun a => e ▸ y.le_comap (fun _ m => (h g).1 m a) m) (by simp)

theorem excess_piece_le {N J : K.Sub Unit} {A B : k.Sub Unit} {C : k.Sub ι} (e : Mat Unit ι) (n : On T N) (a : On Tᶜ A) (c : On Tᶜ C) (d : Disjoint T R)
    (b : On R B) (j : On Rᶜ J) (a' : On Rᶜ A) (r : 1 - rk N ≤ ρ) : exc (J.map e ⊔ y C) ((N ⊔ y B).pow ι) ≤
      exc J (N ⊔ y A) * (1 - rk B) + ρ * (dist (A ⊔ B) ((C ⊔ B.pow ι).comap e) + exc C (B.pow ι)) := by
  have b' := On.compl b d
  have := (sub_nonneg.2 (rk_le_one _)).trans r
  have mul {κ : Type} [Finite κ] {X Y : k.Sub κ} (o : On Tᶜ X) (o' : On Tᶜ Y) : exc (y X ⊔ N.pow κ) (y Y ⊔ N.pow κ) ≤ ρ * exc X Y := by
    rw [excess_sup_pow₂ (On.indep (y.on o) n disjoint_compl_left) (On.indep (y.on o') n disjoint_compl_left), mul_comm]
    exact mul_le_mul r (y.excess_spec_le ..) (exc_nonneg ..) this
  have oD : On Tᶜ (C ⊔ B.pow ι) := Class.sup _ c (Class.pow _ b')
  have h₁ := mul oD (Class.pow _ b')
  have h₂ := mul (Class.sup _ a b') (Class.comap _ (f := e) oD)
  have h₃ := excess_sup_pow₂ (On.indep j (y.on b) disjoint_compl_left) (On.indep (Class.sup _ (On.compl n d.symm) (y.on a')) (y.on b) disjoint_compl_left)
  simp only [pow_unit, y.rk_eq] at h₂ h₃
  rw [show exc (C ⊔ B.pow ι) (B.pow ι) = exc C (B.pow ι) by simp [exc]] at h₁
  grw [← excess_le_dist₂, mul_add, ← h₁, ← h₂, ← h₃, excess_triangle₄ _ (y (C ⊔ B.pow ι) ⊔ N.pow ι), ← add_assoc]
  refine add_le_add ?_ (by rw [Lin.Sub.pow_sup, Lax.map_pow, sup_comm (N.pow ι)])
  calc _ ≤ exc (J.map e) (y (C ⊔ B.pow ι) ⊔ N.pow ι) := by
        simp only [exc, sup_assoc, sup_of_le_right (le_sup_of_le_left (b := N.pow ι) (y.mono (le_sup_left (a := C) (b := B.pow ι)))), le_rfl]
    _ ≤ exc J (y ((C ⊔ B.pow ι).comap e) ⊔ N) := by
        rw [excess_map_eq_excess_comap₂]
        exact excess_mono₃ le_rfl (sup_le ((y.comap_le ..).trans (by gcongr; exact le_sup_left)) (by grw [← le_sup_right, ← pow_le_comap, pow_unit]))
    _ ≤ _ := (excess_triangle₄ _ (y (A ⊔ B) ⊔ N) _).trans (add_le_add (excess_mono₃ le_sup_left (by grw [← y.sup_le]; order)) le_rfl)

theorem le_rankModulo_map_sup_add_dist {L : Lin} [Sited L] {N J A B : L.Sub Unit} {C : L.Sub ι} (e : Mat Unit ι) (fn : Flat N) (fb : Flat B) (n : On T N) (a : On Tᶜ A) (c : On Tᶜ C)
    (d : Disjoint T R) (b : On R B) (j : On Rᶜ J) (a' : On Rᶜ A) (r : 1 - rk N ≤ ρ) (α x : ℝ) : exc J (N ⊔ A) * α + (1 - rk N) * x ≤
      exc (J.map e ⊔ C) ((N ⊔ B).pow ι) + ρ * (dist (A ⊔ B) ((C ⊔ B.pow ι).comap e) + |exc C (B.pow ι) - x| + |1 - rk B - α|) := by
  have b' := On.compl b d
  have i {κ : Type} [Finite κ] {X : L.Sub κ} (o : On Tᶜ X) := On.indep o n disjoint_compl_left
  have oD : On Tᶜ (C ⊔ B.pow ι) := Class.sup _ c (Class.pow _ b')
  have h₁ : exc (J.map e ⊔ C) ((N ⊔ B).pow ι) = exc (J.map e) (N.pow ι ⊔ (C ⊔ B.pow ι)) + exc C (N.pow ι ⊔ B.pow ι) := by
    simp only [exc, Lin.Sub.pow_sup, sup_assoc, sup_left_comm (N.pow ι) C]; ring
  rw [excess_map_eq_excess_comap₂, fn.comap_sup (i oD), fn.excess_pow_sup (i c) (i (Class.pow _ b'))] at h₁
  have h₂ := fn.excess_pow_sup (i (Class.comap _ (f := e) oD)) (i (Class.sup _ a b'))
  have h₃ := fb.excess_pow_sup (On.indep j b disjoint_compl_left) (On.indep (Class.sup _ (On.compl n d.symm) a') b disjoint_compl_left)
  generalize (C ⊔ B.pow ι).comap e = D at *
  simp only [pow_unit] at h₁ h₂ h₃
  have h₄ : exc J (B ⊔ (N ⊔ A)) ≤ exc J (N ⊔ D) + exc D (N ⊔ (A ⊔ B)) := by
    rw [show B ⊔ (N ⊔ A) = N ⊔ (A ⊔ B) by order]
    exact (excess_triangle₄ _ (N ⊔ D) _).trans_eq (by simp only [exc]; congr 3; order)
  have h₅ : exc J (N ⊔ A) ≤ ρ := (excess_mono₃ le_top le_sup_left).trans (by simpa [exc] using r)
  have p := sub_nonneg.2 (rk_le_one N)
  have := mul_le_mul r ((excess_le_dist₂ D (A ⊔ B)).trans (dist_comm ..).le) (exc_nonneg ..) (p.trans r)
  have := (mul_le_mul_of_nonneg_left (neg_le_abs (exc C (B.pow ι) - x)) p).trans (mul_le_mul_of_nonneg_right r (abs_nonneg _))
  have := (mul_le_mul_of_nonneg_left (neg_le_abs (1 - rk B - α)) (exc_nonneg ..)).trans (mul_le_mul_of_nonneg_right h₅ (abs_nonneg _))
  linarith

structure Source (n : ℕ) where
  g : k.Map Unit (Fin n)
  G : K.Map Unit (Fin n)
  β : K.Map Unit Unit
  bijective : Function.Bijective β
  point : y g.graph = (G.comp β).graph

namespace Source
variable {y} (s : Source y n)

structure Lies (T : Set Site) : Prop where
  g : On T s.g.graph
  G : On T s.G.graph
  β : On T s.β.graph

variable {s} in
theorem Lies.mono (h : s.Lies T) (l : T ⊆ U) : s.Lies U := ⟨On.mono h.g l, On.mono h.G l, On.mono h.β l⟩

theorem isPacking : IsPacking s.β.graph := by
  have h {u} (m : u ∈ s.β.graph) : s.β (u ∘ .inl) = u ∘ .inr := Lin.Map.mem_graph.1 m
  have z {u : Unit ⊕ Unit → K.M} (a : u ∘ .inl = 0) (b : u ∘ .inr = 0) : u = 0 := by rw [← Sum.elim_comp_inl_inr u, a, b]; simp
  refine ⟨⟨⊤, by ext; rw [mem_map_fst]; simp⟩, by ext u; rw [mem_map_snd]; simpa using s.bijective.2 u, ?_, ?_⟩ <;> refine le_bot_iff.1 fun u ⟨m, e⟩ => ?_
  · replace e : u ∘ .inl = 0 := by simpa [funext_iff] using e
    exact z e (by rw [← h m, e, map_zero])
  · replace e : u ∘ .inr = 0 := by simpa [funext_iff] using e
    exact z (s.bijective.1 (by rw [h m, e, map_zero])) e

theorem le_turn (e : Mat Unit ι) (J) {C : k.Sub ι} (o : s.Lies T) (c : On Tᶜ C) : (s.β.image (y J)).map e ⊔ y C ≤ turn s.β.graph (y (J.map e ⊔ C)) := by
  have : s.β.image (y J) = turnEmb s.isPacking (y J) := by ext; simp [turnEmb_apply, mem_turn, Lin.Map.mem_graph, Unique.forall_iff, eq_comm]
  rw [← turnEmb_apply s.isPacking]
  grw [← y.sup_le, ← y.map_le]
  simp [this, turnEmb_of_indep _ (On.indep (y.on c) o.β disjoint_compl_left)]

variable [ValuedField K] {Z : k.Sub Unit} {M : K.Mod Unit}

structure Onto (Z : k.Sub Unit) (M : K.Mod Unit) : Prop where
  range : s.g.range = Z.pow _
  act : s.G.act (ball 0) = M.pow _
  comm : M ≋ lat (y Z)

variable (y n T) in
theorem exists_lies : ∃ s : Source y n, s.Lies T :=
  ⟨⟨.ofMat 0, .ofMat 0, .ofMat 1, by simp [Function.Bijective, Function.Injective, Function.Surjective], by
    rw [show (Lin.Map.ofMat 0 : K.Map Unit (Fin n)).comp (.ofMat 1) = .ofMat 0 by ext; simp]; simp only [Lin.Map.graph_ofMat]; exact y.map_relOfMat (0 : Mat Unit (Fin n))⟩,
    by constructor <;> simp only [Lin.Map.graph_ofMat] <;> exact Class.relOfMat _⟩

theorem exists_onto (room : ∀ R : Set Site, R.Countable → ∃ σ : Equiv.Perm Site, (∀ s ∈ T, σ s = s) ∧ σ '' R ⊆ U) (z : On T Z)
    (m : ValuedField.Lies T M) (comm : M ≋ lat (y Z)) {g : k.Map Unit (Fin n)} {g' : K.Map _ _}
    (e : y g.graph = g'.graph) (r : g.range = Z.pow _) (r' : g'.range = (y Z).pow _) : ∃ s : Source y n, s.Lies U ∧ s.Onto Z M := by
  obtain ⟨G, β, b, rfl, a⟩ := exists_generators g' (M := M.pow _) (by rw [r', lat_pow]; exact ⟨comm.1.pow, comm.2.pow⟩)
  obtain ⟨⟨T₁, c₁, o₁⟩, ⟨T₂, c₂, o₂⟩, T₃, c₃, o₃⟩ := And.intro (exists_on g.graph) (And.intro (exists_on G.graph) (exists_on β.graph))
  obtain ⟨σ, fix, into⟩ := room _ ((c₁.union c₂).union c₃)
  simp only [Set.image_union, Set.union_subset_iff] at into
  refine ⟨⟨(perm σ).onMap g, (perm σ).onMap G, (perm σ).onMap β, Hom.onMap_bijective _ b, ?_⟩,
    ⟨by simpa using On.mono (On.image o₁ σ) into.1.1, by simpa using On.mono (On.image o₂ σ) into.1.2, by simpa using On.mono (On.image o₃ σ) into.2⟩, ?_, ?_, comm⟩
  · rw [← Hom.onMap_comp, ← Hom.map_graph, ← Hom.map_graph, ← e]; exact y.map_perm ..
  · simpa [On.fixed z fix] using congr(perm σ $r)
  · simpa [move_act, ValuedField.Lies.fixed m fix] using congr(move σ $a)

variable {s} (h : s.Onto Z M)
include h

theorem Onto.rank (A : K.Sub Unit) : 1 - rk (s.G.preimage (A.pow _)) = n * exc (y Z) A := by
  have r : s.G.image ⊤ = (y Z).pow _ := by simpa [show span M = y Z by simpa using h.comm.1.span_le.antisymm h.comm.2.span_le] using congr(span $h.act)
  have := excess_preimage_eq_image s.G ⊤ (A.pow _)
  rw [r, excess_of_ge₂ le_top] at this; simpa using this

theorem Onto.shares {k' : Lin} [Tensor k'] {σ : SitedFieldEmbedding k k'} (r : Retraction σ U) (d : Disjoint T U) {w : Weight P} {γ : Weight P'} {A B : P → K.Sub Unit}
    {A' B' : P' → k'.Sub Unit} (o : s.Lies T) (a : ∀ z, On T (A z)) (a' : ∀ z, On T (A' z)) (b : ∀ z, On Tᶜ (B z)) (b' : ∀ z, On Tᶜ (B' z)) (p : 0 < θ) (p₀ : 0 < θ₀)
    (le : ∀ H > 0, ∀ J : k'.Sub (ι × Fin n), On Uᶜ J → (w fun z => excMod H (y (r J)) ((A z ⊔ B z).pow _)) ≤ γ fun z => exc J ((A' z ⊔ B' z).pow _))
    {J : k'.Sub ι} (j : On Uᶜ J) : (w fun z => excMod θ (turn s.β.graph (y (r J))) ((s.G.preimage ((A z).pow _) ⊔ B z).pow ι)) ≤
      (γ fun z => exc J (((σ.onMap s.g).preimage ((A' z).pow _) ⊔ B' z).pow ι)) + Nat.card ι * n * w fun z => exc ⊤ (A z) - excMod θ₀ (y Z) (A z) := by
  have og : On T (σ.onMap s.g).graph := by simpa using σ.on o.g
  have oc : On Uᶜ (copies ι s.g).graph := on_copies (On.compl o.g d.symm)
  have eq : σ (copies ι s.g).graph = (copies ι (σ.onMap s.g)).graph := point_copies σ.toPoint σ.map_graph
  have image := y.mono (r.image_le (f := copies ι (σ.onMap s.g)) (show On _ _ from eq ▸ σ.on oc) (eq ▸ r.fixes oc) j)
  have act : (copies ι s.G).act (ball 0) = M.pow _ := by
    have : (ball 0 : K.Mod ι).map (.pull Prod.fst) = (ball 0 : K.Mod Unit).right ι :=
      (map_ball_of_section (.pull (·, ())) fun _ => by ext; simp).trans (by simp)
    rw [copies, act_comp, act_ofMat, this, act_right, h.act, pow_right]
  have := excMod_preimage_le w (copies ι s.G) (Z := (y Z).pow _) (J := turn s.β.graph (y (r J))) (B := fun z => (A z ⊔ B z).pow _)
    (by rw [act, lat_pow]; exact ⟨h.comm.1.pow, h.comm.2.pow⟩) p p₀ fun H q => le_trans (w.mono' (by fun_prop) (by fun_prop) fun z =>
      excMod_le_excMod q le_rfl (le_trans (fun u m => ?_) ((y.image_le (point_copies y s.point) (r J)).trans image)) le_rfl)
    (le H q ((copies ι (σ.onMap s.g)).image J) (Class.relImage _ (eq ▸ σ.on oc) j))
  · simp only [← excess_preimage_eq_image, preimage_copies] at this
    simp only [Lin.Sub.pow_sup (κ := Fin n), preimage_sup_pow o.G (Class.pow _ (a _)) (b _), preimage_sup_pow og (Class.pow _ (a' _)) (b' _), pow_unit] at this
    grw [this, ← w.const_mul]
    gcongr with z
    rw [excMod_eq_excess _ _ p₀, excMod_eq_excess _ _ p₀, Lax.map_pow, Lax.map_pow, excess_pow, excess_pow, ← mul_sub, Nat.card_prod, Nat.card_fin, Nat.cast_mul]
    gcongr _ * ?_
    grw [excess_mono₃ (le_top (a := y Z)) le_rfl]
    simp only [exc, top_sup_eq, (redMod θ₀).rk_eq, sub_sub_sub_cancel_right]
    gcongr; exact le_sup_left
  obtain ⟨u, m', rfl⟩ := Lin.Map.mem_image.1 m
  obtain ⟨v, m, e⟩ := mem_turn.1 m'
  exact Lin.Map.mem_image.2 ⟨v, m, by ext p; simpa using congr(s.G $(Lin.Map.mem_graph.1 (e p.1)) p.2)⟩

end Source
end RankTwoForms.Congruence.Limit
