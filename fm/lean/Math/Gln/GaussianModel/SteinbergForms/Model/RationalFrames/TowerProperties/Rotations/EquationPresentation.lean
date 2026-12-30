import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties.Rotations.JetRanks
import Gln.GaussianModel.SteinbergForms.Frames.Shadows.CellDependence
import Gln.GaussianModel.SteinbergForms.Variety.Sections

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets
open SteinbergRankThree (JetPiece)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)
  {q : JetPiece Ω} {E α φ φ' : Cell G} {R : Set Site} {T T' : Frame Ω G P} {X Y Z A B C N : Ω.Sub Unit} {ε : ℝ}

omit [Complete Ω] [IsRich Ω] in
private theorem on_parts (o : On R (X.prod Y)) : On R X ∧ On R Y := ⟨by simpa using Class.map _ (f := .fst) o, by simpa using Class.map _ (f := .snd) o⟩

section
variable (e : S.IsCell E) (a : v.field A)
include e a

theorem sizeOn_le_of_compl (b : v.field B) (c : v.const C) (i : IsCompl A C) (l : X ≤ C) (oA : On R A) (oC : On R C) (oZ : On Rᶜ Z) (oB : On Rᶜ B) :
    v.sizeOn E ⟨X, Z, B⟩ ≤ v.sizeOn E ⟨X, Z, A ⊔ B⟩ := by
  obtain ⟨U, D, ux, uz, ub, u⟩ := v.exists_jetEmb_off e X Z B (A.prod C)
  obtain ⟨ua, uc⟩ := on_parts u
  have := D.on a ua oA
  have split {Z A : Ω.Sub Unit} (t : A ⊔ C = ⊤) (i : Indep Z A) (j : Indep Z C) : Z ≤ Z ⊓ C ⊔ A := by
    have := i.inf_sup j
    rw [t, inf_top_eq] at this
    exact this.le.trans (by order)
  have c' : (v.field.toClass ⊓ On Uᶜ) C := ⟨v.const_le c, uc⟩
  have a' : (v.field.toClass ⊓ On Uᶜ) A := ⟨a, ua⟩
  have b' : (v.field.toClass ⊓ On Uᶜ) B := ⟨b, ub⟩
  have h : Z ≤ Z ⊓ C ⊔ D.emb A := split (by rw [← D.const c uc, ← D.emb.map_sup a' c', i.sup_eq_top]; simp) (by sites) (by sites)
  have k : D.emb B ≤ D.emb (B ⊓ C ⊔ A) := excess_eq_zero₂.1 <| by
    rw [D.emb.exc_apply_apply b' (Class.sup _ (Class.inf _ b' c') a'), excess_eq_zero₂]; exact split i.sup_eq_top (by sites) (by sites)
  rw [D.emb.map_sup (Class.inf _ b' c') a', D.emb.map_inf b' c', D.const c uc] at k
  have z : D.emb A ⊓ C = ⊥ := by rw [← D.const c uc, ← D.emb.map_inf a' c', i.inf_eq_bot]; simp
  rw [D.sizeOn_eq b ⟨ux, uz, ub⟩, D.sizeOn_eq (Class.sup _ a b) ⟨ux, uz, Class.sup _ ua ub⟩]
  dsimp only
  rw [D.emb.map_sup a' b']
  calc _ = exc X ((Z ⊔ D.emb B) ⊓ C ⊔ D.emb A) := by
        rw [← excess_inf_of_le₅ (B := _ ⊔ D.emb A) l, sup_inf_assoc_of_le _ inf_le_right, z, sup_bot_eq, excess_inf_of_le₅ l]
    _ ≤ _ := excess_mono₃ le_rfl (sup_le (h.trans (by gcongr; simp)) (sup_le le_sup_right (k.trans (by gcongr; simp))))

theorem sizeOn_mul_le_add (f : v.field q.ker) (oY : On R Y) (oZ : On R Z) (oA : On R A) (o : On Rᶜ q.src) :
    v.sizeOn E (⟨X, Z, A⟩ * q) ≤ v.sizeOn E ⟨X, Z ⊔ Y, A⟩ + v.sizeOn E (⟨Y, Z, A⟩ * q) := by
  obtain ⟨U, D, ua, u, w, x⟩ := v.exists_jetEmb_off e A (X.prod q.src) (Y.prod q.rel) (Z.prod q.ker)
  obtain ⟨ux, us⟩ := on_parts u
  obtain ⟨uy, ur⟩ := on_parts w
  obtain ⟨uz, uk⟩ := on_parts x
  have := D.on a ua oA
  rw [D.sizeOn_eq (p := ⟨X, Z, A⟩ * q) (Class.sup _ a f) (.mul ⟨ux, uz, ua⟩ ⟨us, ur, uk⟩),
    D.sizeOn_eq (p := ⟨X, Z ⊔ Y, A⟩) a ⟨ux, Class.sup _ uz uy, ua⟩, D.sizeOn_eq (p := ⟨Y, Z, A⟩ * q) (Class.sup _ a f) (.mul ⟨uy, uz, ua⟩ ⟨us, ur, uk⟩)]
  simp only [SteinbergRankThree.JetPiece.mul_src, SteinbergRankThree.JetPiece.mul_rel, SteinbergRankThree.JetPiece.mul_ker, D.emb.map_sup ⟨a, ua⟩ ⟨f, uk⟩]
  refine (excess_triangle₄ _ ((Z ⊔ Y ⊔ D.emb A) ⊓ q.src) _).trans (add_le_add (excess_inf_right_le ..) ?_)
  rw [sup_right_comm, Indep.sup_inf (by sites) (by sites), ← excess_sup_self₈ (Y ⊓ q.src)]
  exact excess_mono₃ (sup_le (le_sup_of_le_right (inf_le_of_left_le (sup_le_sup le_sup_left le_sup_left))) le_sup_left) le_rfl

theorem sizeOn_sup_le (X Y Z) : v.sizeOn E ⟨X ⊔ Y, Z, A⟩ ≤ v.sizeOn E ⟨X, Z, A⟩ + v.sizeOn E ⟨Y, Z, A⟩ := by
  obtain ⟨U, D, x, y, z, u⟩ := v.exists_jetEmb_off e X Y Z A
  rw [D.sizeOn_eq a ⟨Class.sup _ x y, z, u⟩, D.sizeOn_eq a ⟨x, z, u⟩, D.sizeOn_eq a ⟨y, z, u⟩]
  exact excess_sup_le₂ ..

theorem sizeOn_le_of_le (b : v.field B) (x : X ≤ Y) (z : N ≤ Z) (l : B ≤ A) : v.sizeOn E ⟨X, Z, A⟩ ≤ v.sizeOn E ⟨Y, N, B⟩ := by
  simpa [excess_eq_zero₂.2 (le_sup_of_le_left x), excess_eq_zero₂.2 z, excess_eq_zero₂.2 l] using v.sizeOn_le (p := ⟨X, Z, A⟩) (q := ⟨Y, N, B⟩) e a b

theorem sizeOn_const_inf (n : v.const N) (oN : On R N) (oA : On R A) (y : On Rᶜ Y) (z : On Rᶜ Z) : v.sizeOn E ⟨Y ⊓ N, Z, A⟩ = exc Y Z * exc N A := by
  have := v.sizeOn_mul_rel (p := ⟨N, ⊥, A⟩) e a ⟨oN, Class.bot _, oA⟩ y z
  simpa [sizeOn, v.acts_bot e a, v.acts_const_left e a n, inf_comm, mul_comm] using this

end

theorem excess_jets_sup_eq (m : T ∈ v.frames) (f : S.Fits T E) (y : v.dom T Y) (o : On T.sitesᶜ X) :
    exc (v.jets T E Y) (T.K v.pt E ⊔ X) = T.unit * E.area * (v.acts E X Y + rk Y - rk X) := by
  have : exc (T.mark v.pt E X) (v.jets T E Y) = exc (X ⊓ T.space.pow Unit) (v.jets T E Y) := by
    rw [exc, Frame.mark, sup_right_comm, sup_eq_right.2 (v.K_le_jets T E Y), sup_comm, exc]
  rw [sup_comm, ← pow_unit (T.K _ _), ← T.excess_mark_right _ _ (v.jets_le ..), excess_swap₂, this, v.excess_jets_eq_acts m f y o, v.rk_jets m f y, S.rk_mark f _ o]
  ring

theorem excess_graph_act_le (m : T ∈ v.frames) (f : S.Fits T α) (y : v.dom T Y) (u : G) :
    exc (v.Γ T Y) (T.K (u • v.pt) α ⊔ v.act u Y) ≤ T.unit * α.area * v.acts α Y Y := by
  rw [← v.act_const u (v.const_Γ T Y), ← v.act_K u m, ← PHom.map_sup _ (v.field_K m α) y.1,
    (v.act u).exc_apply_apply (v.const_le (v.const_Γ T Y)) (Class.sup _ (v.field_K m α) y.1)]
  grw [v.Γ_le_jets m f y, v.excess_jets_sup_eq m f y y.2, add_sub_cancel_right]

variable {v} in
theorem SmallDeficitClass.exists_wide (a : v.SmallDeficitClass A) (c : ℝ) (p : 0 < ε) : ∃ w, ∀ T ∈ v.frames, w ≤ T.width.least → On T.sitesᶜ A → c * v.deficit T A ≤ ε := by
  obtain ⟨a, D, h⟩ := a
  refine ⟨|c| * D / ε, fun T m w o => ?_⟩
  have := v.deficit_nonneg m ⟨a, o⟩
  grw [le_abs_self c, h T m o]
  rwa [← mul_div_assoc, div_le_comm₀ (show 0 < T.width.least from lt_min (T.width_pos 0) (T.width_pos 1)) p]

theorem exists_wide_split (s : E.supp ⊆ S.nhd) (a : v.SmallDeficitClass A) (c : v.const C) (i : IsCompl A C) (p : 0 < ε) :
    ∃ w, ∀ T ∈ v.frames, w ≤ T.width.least → On T.sitesᶜ A → On T.sitesᶜ C → ∀ Z, v.const Z → On T.sitesᶜ Z →
      exc (Z ⊓ T.space) (Z ⊓ (C ⊓ T.space ⊔ v.Γ T A) ⊔ T.K v.pt E) ≤ T.unit * ε := by
  obtain ⟨D, d, w, h⟩ := v.exists_le_excess_grid s
  obtain ⟨w', k⟩ := SmallDeficitClass.exists_wide a D p
  refine ⟨max w w', fun T m l oA oC Z z oZ => ?_⟩
  obtain ⟨f, h⟩ := h T m (le_of_max_le_left l)
  have oT := T.on_space
  have oK := T.on_K v.pt E
  have pos : 0 < rk T.space := T.rk_pos
  have bot : C ⊓ T.space ⊓ v.Γ T A = ⊥ := by
    simpa [i.symm.inf_eq_bot, v.Γ_const m c oC, v.Γ_const m (X := (⊥ : Ω.Sub Unit)) (Class.bot _) (Class.bot _)] using (v.Γ_inf m ⟨v.const_le c, oC⟩ ⟨a.1, oA⟩).symm
  have r := rk_sup_add_inf (C ⊓ T.space) (v.Γ T A)
  have r' : rk C = 1 - rk A := by
    have := rk_sup_add_inf A C
    simp [i.sup_eq_top, i.inf_eq_bot] at this; linarith
  rw [bot, rk_bot, add_zero, Indep.rk_inf (R := C) (by sites), r'] at r
  have le : C ⊓ T.space ⊔ v.Γ T A ≤ T.space := sup_le inf_le_right (by simpa using v.Γ_le T A)
  have cM : v.const (C ⊓ T.space ⊔ v.Γ T A) := Class.sup _ (Class.inf _ c (v.const_space m)) (v.const_Γ T A)
  generalize C ⊓ T.space ⊔ v.Γ T A = M at r le cM
  have x := excess_inf_inf Z T.space Z M
  rw [excess_self₃, excess_of_ge₂ le, excess_of_ge₂ (inf_le_inf_left _ le), Indep.rk_inf (Q := T.space) (by sites), r] at x
  have y : rk Z - rk (Z ⊓ M) / rk T.space ≤ v.deficit T A := by
    rw [deficit, sub_div' pos.ne', sub_div' pos.ne', div_le_div_iff_of_pos_right pos]; linarith
  have n := v.isSection_const m z
  rw [pow_unit] at n
  replace h := h (Y := Z ⊓ M) (A := Z) ⟨Class.inf _ z cM, by simpa using inf_le_of_right_le le,
    fun p => (n.thin p).mono fun _ => (excess_mono₃ (inf_le_inf_left _ le) le_rfl).trans⟩ ⟨v.const_le z, oZ⟩
  have t := Maass.excess_inf_sup_of_on_compl₂ (S := T.sites) oT oK oZ (Class.bot _)
  rw [sup_bot_eq, excess_bot₂, S.exc_K f, inf_comm] at t
  have := T.unit_pos
  grw [y, k T m (le_of_max_le_right l) oA, pow_unit] at h
  rw [excess_sup_eq_sub₄, sup_eq_left.2 (inf_le_inf_left _ le), t]; linarith

noncomputable def presents (T T' : Frame Ω G P) (Y A C : Ω.Sub Unit) : Ω.Sub Unit := (v.Γ T Y ⊓ T'.space ⊔ T.space ⊓ v.Γ T' A) ⊓ C

theorem const_presents (m : T ∈ v.frames) (m' : T' ∈ v.frames) (c : v.const C) : v.const (v.presents T T' Y A C) :=
  Class.inf _ (Class.sup _ (Class.inf _ (v.const_Γ ..) (v.const_space m')) (Class.inf _ (v.const_space m) (v.const_Γ ..))) c

theorem presents_le : v.presents T T' Y A C ≤ T.space ⊓ T'.space := inf_le_of_left_le (by grw [v.Γ_le, v.Γ_le]; simp)

theorem on_presents (y : On R Y) (a : On R A) (c : On R C) : On (T.sites ∪ T'.sites ∪ R) (v.presents T T' Y A C) := by
  unfold presents; sites [v.on_Γ T y, v.on_Γ T' a, T.on_space, T'.on_space]

theorem sizeOn_presents_le (e : S.IsCell E) (m : T ∈ v.frames) (m' : T' ∈ v.frames) (f : S.Fits T α) (f' : S.Fits T' α)
    (y : v.field Y) (a : v.field A) (c : v.const C) (i : IsCompl A C) (k : v.field q.ker) (oY : On R Y) (oA : On R A) (oC : On R C)
    (d : Disjoint T.sites R) (d' : Disjoint T'.sites (T.sites ∪ R)) (o : q.In (On (T.sites ∪ T'.sites ∪ R)ᶜ)) (u : G) :
    v.sizeOn E (v.equation T T' α (v.presents T T' Y A C) u u * q) ≤
      T.unit * α.area * (T'.unit * α.area) * (v.sizeOn E (⟨v.act u Y, ⊥, v.act u A⟩ * q) + v.acts α Y Y + v.acts α A A) := by
  obtain ⟨os, or, ok⟩ := o
  have hY := v.excess_graph_act_le m f ⟨y, by sites⟩ u
  have hA := v.excess_graph_act_le m' f' ⟨a, by sites⟩ u
  have j : IsCompl (v.act u A) C := by
    rw [← v.act_const u c]
    exact .of_eq (by rw [← PHom.map_inf _ a (v.const_le c), i.inf_eq_bot]; simp) (by rw [← PHom.map_sup _ a (v.const_le c), i.sup_eq_top]; simp)
  have oZ := v.on_Γ T oY
  have oB := v.on_Γ T' oA
  have oT := T.on_space
  have oT' := T'.on_space
  have oK := T.on_K (u • v.pt) α
  have oK' := T'.on_K (u • v.pt) α
  have k' : v.field (T'.K (u • v.pt) α) := T'.K_smul .. ▸ v.field_K m' _
  have b := v.const_Γ T' A
  have n := v.const_space m'
  have l : v.Γ T Y ≤ T.space := by simpa using v.Γ_le T Y
  have lK := T.K_le (u • v.pt) α
  replace oY := (v.act u).on y oY
  replace oA := (v.act u).on a oA
  replace a := v.act.mem u a
  simp only [← S.exc_K f (u • v.pt), ← S.exc_K f' (u • v.pt), equation, presents] at hY hA ⊢
  clear i y
  generalize T.K (u • v.pt) α = K, T'.K (u • v.pt) α = K', v.Γ T Y = Z, v.Γ T' A = B, v.act u Y = Y, v.act u A = A at *
  have ak := Class.sup _ a k'
  have main : v.sizeOn E (⟨Y ⊓ T.space ⊓ T'.space, K, A ⊔ K'⟩ * q) = v.sizeOn E (⟨Y, ⊥, A⟩ * q) * exc T.space K * exc T'.space K' := by
    rw [← v.sizeOn_mul_rel (R := T.sitesᶜ) e (Class.sup _ a k) (by constructor <;> dsimp <;> sites) (by sites) (by sites),
      ← v.sizeOn_mul_ker (R := T'.sitesᶜ) e (by simpa using Class.sup _ a k) n k' (by constructor <;> dsimp <;> sites) (by sites) (by sites)]
    congr 1; apply SteinbergRankThree.JetPiece.ext <;> dsimp <;> order
  have h₁ : v.sizeOn E ⟨Z ⊓ T'.space, K ⊔ Y ⊓ T.space ⊓ T'.space, A ⊔ K'⟩ ≤ exc Z (K ⊔ Y) * exc T'.space K' := by
    have z (X) (o : On T'.sitesᶜ X) := v.sizeOn_const_inf (Z := ⊥) e k' n oT' oK' o (Class.bot _)
    have s := v.sizeOn_le_of_le (X := Z ⊓ T'.space) (N := (K ⊔ Y ⊓ T.space) ⊓ T'.space) (Z := K ⊔ Y ⊓ T.space ⊓ T'.space) e ak k' le_rfl
      (by rw [Indep.sup_inf (by sites) (by sites)]; order) le_sup_right
    simp only [sizeOn, sup_bot_eq, v.acts_bot e k', sub_zero, excess_bot₂] at z
    refine s.trans_eq ?_
    rw [sizeOn]; dsimp only
    rw [← Indep.sup_inf (by sites) (by sites), z _ (by sites), z _ (by sites), ← sub_mul, ← exc, ← sup_inf_assoc_of_le _ lK, excess_inf_of_le₅ l]
  have h₂ : v.sizeOn E ⟨T.space ⊓ B, K ⊔ Y ⊓ T.space ⊓ T'.space, A ⊔ K'⟩ ≤ exc T.space K * exc B (K' ⊔ A) := by
    rw [sup_comm K', ← v.sizeOn_const_inf (R := T.sitesᶜ) e ak b (by sites) (by sites) (by sites) (by sites)]
    exact v.sizeOn_le_of_le e ak ak le_rfl le_sup_left le_rfl
  refine (v.sizeOn_le_of_compl (X := _ ⊓ C ⊓ q.src) (Z := K ⊔ q.rel) e a (Class.sup _ k' k) c j (by order) oA oC (by sites) (by sites)).trans ?_
  rw [← sup_assoc A]
  refine (v.sizeOn_mul_le_add (Y := Y ⊓ T.space ⊓ T'.space) (Z := K) e ak k (by sites) (by sites) (by sites) os).trans ?_
  have := exc_nonneg T.space K
  have := exc_nonneg T'.space K'
  grw [main, v.sizeOn_le_of_le e ak ak inf_le_left le_rfl le_rfl, v.sizeOn_sup_le e ak, h₁, h₂, hY, hA]
  linarith

theorem exists_le_excess_presents (e : S.IsCell φ) (e' : S.IsCell φ') (y : v.SmallDeficitClass Y) (a : v.SmallDeficitClass A) (c : v.const C) (i : IsCompl A C) (p : 0 < ε)
    (near : ∀ u ∈ φ.supp, exc (v.act u Y) Y ≤ ε) (oY : On R Y) (oA : On R A) (oC : On R C) :
    ∃ w, ∀ T ∈ v.frames, w ≤ T.width.least → S.Fits T φ → Disjoint T.sites R → ∃ w', ∀ T' ∈ v.frames, w' ≤ T'.width.least → S.Fits T' φ' →
      Disjoint T'.sites (T.sites ∪ R) →
        T.unit * φ.area * (T'.unit * φ'.area) * (v.acts φ' Y A - 3 * ε) ≤ exc (v.presents T T' Y A C) (T.K v.pt φ ⊔ T'.K v.pt φ') := by
  have pos := e.pos
  have pos' := e'.pos
  obtain ⟨D, w, fill⟩ := v.excess_jets_sections_le_deficit e.1
  obtain ⟨w', h⟩ := SmallDeficitClass.exists_wide y D (mul_pos pos p)
  refine ⟨max w w', fun T m l f d => ?_⟩
  have unit := T.unit_pos
  have dY : v.dom T Y := ⟨y.1, by sites⟩
  have oZ := v.on_Γ T oY
  have oT := T.on_space
  have oK := T.on_K v.pt φ
  replace fill := fill T m (le_of_max_le_left l) dY
  grw [mul_right_comm, h T m (le_of_max_le_right l) dY.2, pow_unit] at fill
  have low : T.unit * φ.area * (v.acts φ' Y A - ε) ≤ v.sizeOn φ' ⟨v.jets T φ Y, T.K v.pt φ, A⟩ := by
    obtain ⟨V, r, y', a'⟩ := Sys.exists_sites Y A
    obtain ⟨U, D, u⟩ := v.exists_jetEmb e' (T.countable.union r)
    have ua : On Uᶜ A := by sites
    have := D.on a.1 ua oA
    have := v.on_jets m f dY y'
    have k := v.le_acts (Y := D.emb A) (c := exc (D.emb A) Y - ε) e y.1 fun u q => by linarith [excess_triangle₄ (D.emb A) (v.act u Y) Y, near u q]
    rw [D.sizeOn_eq a.1 (by constructor <;> dsimp <;> sites), v.excess_jets_sup_eq (X := D.emb A) m f dY (by sites), D.acts_eq a.1 ua (Y := Y) (by sites)]
    gcongr _ * ?_; linarith [excess_swap₂ Y (D.emb A)]
  replace low : T.unit * φ.area * (v.acts φ' Y A - 2 * ε) ≤ v.sizeOn φ' ⟨v.Γ T Y, T.K v.pt φ, A⟩ := by
    have := v.sizeOn_le (p := ⟨v.jets T φ Y, T.K v.pt φ, A⟩) (q := ⟨v.Γ T Y, T.K v.pt φ, A⟩) e' a.1 a.1
    simp only [excess_self₃] at this; linarith
  refine (v.exists_wide_split (ε := T.unit * φ.area * φ'.area * ε) e'.1 a c i (by positivity)).imp fun _ k T' m' l' f' d' => ?_
  have oB := v.on_Γ T' oA
  have oT' := T'.on_space
  have dA : v.dom T' A := ⟨a.1, by sites⟩
  replace k := k T' m' l' dA.2 (by sites) _ (v.const_Γ T Y) (by sites)
  replace low := mul_le_mul_of_nonneg_left low (mul_pos T'.unit_pos pos').le
  rw [← v.excess_eq_sizeOn m' f' a.1 (by constructor <;> dsimp <;> sites)] at low
  have lZ : v.Γ T Y ≤ T.space := by simpa using v.Γ_le T Y
  have lB : v.Γ T' A ≤ T'.space := by simpa using v.Γ_le T' A
  have lK : T'.K v.pt φ' ≤ v.jets T' φ' A := by simpa using v.K_le_jets T' φ' A
  have lJ := v.Γ_le_jets m' f' dA
  have le : v.Γ T Y ⊓ (C ⊓ T'.space ⊔ v.Γ T' A) ≤ v.presents T T' Y A C ⊔ T.space ⊓ v.Γ T' A := by
    rw [presents, inf_sup_assoc_of_le _ le_sup_right]
    refine le_inf (le_sup_of_le_left (inf_le_inf_left _ (sup_le inf_le_right lB))) ((inf_le_inf_right _ lZ).trans ?_)
    rw [Indep.inf_sup (by sites) (by sites)]
    exact sup_le_sup_right (inf_le_of_right_le inf_le_left) _
  generalize v.Γ T Y ⊓ (C ⊓ T'.space ⊔ v.Γ T' A) = M, v.presents T T' Y A C = U at k le ⊢
  have x : exc (M ⊔ T'.K v.pt φ') (T.K v.pt φ ⊔ v.jets T' φ' A) ≤ exc U (T.K v.pt φ ⊔ T'.K v.pt φ') :=
    (excess_mono₃ (by clear * - le lK lJ; order) le_rfl).trans ((excess_sup_self₈ U _).trans_le (by gcongr))
  linarith [excess_triangle₄ (v.Γ T Y ⊓ T'.space) (M ⊔ T'.K v.pt φ') (T.K v.pt φ ⊔ v.jets T' φ' A)]

theorem exists_smallDeficitClass_on_compl (r : R.Countable) (a : v.field A) (o : On Rᶜ A) (p : 0 < ε) : ∃ B, v.SmallDeficitClass B ∧ On Rᶜ B ∧ dist A B < ε := by
  obtain ⟨B, b, d⟩ := v.exists_smallDeficitClass_dist_lt a p
  obtain ⟨g, e, o⟩ := exists_perm_off r o B
  exact ⟨_, v.smallDeficitClass_perm b g, o, by rw [← e]; simpa [dist_eq_excess_add_excess] using d⟩

theorem sizeOn_act_le {E Y' A'} (e : S.IsCell E) (y : v.field Y) (a : v.field A) (y' : v.field Y') (a' : v.field A') (k : v.field q.ker) (u : G) :
    v.sizeOn E (⟨v.act u Y', ⊥, v.act u A'⟩ * q) ≤ v.sizeOn E (⟨v.act u Y, ⊥, v.act u A⟩ * q) + dist Y Y' + dist A A' := by
  refine (v.sizeOn_le (p := ⟨v.act u Y', ⊥, v.act u A'⟩ * q) (q := ⟨v.act u Y, ⊥, v.act u A⟩ * q) e (Class.sup _ (v.act.mem u a') k)
    (Class.sup _ (v.act.mem u a) k)).trans ?_
  have h := (excess_mono₃ le_rfl (le_sup_left (b := ⊥ ⊔ q.rel))).trans (excess_inf_right_le (v.act u Y') (v.act u Y) q.src)
  simp only [SteinbergRankThree.JetPiece.mul_src, SteinbergRankThree.JetPiece.mul_rel, SteinbergRankThree.JetPiece.mul_ker, excess_self₃]
  linarith [excess_sup_right_le (v.act u A) (v.act u A') q.ker, (v.act u).exc_apply_apply y' y, (v.act u).exc_apply_apply a a', excess_le_dist₂ A A', excess_le_dist₂ Y' Y, dist_comm Y Y']

theorem exists_near_pad (r : R.Countable) (a : v.field A) (o : On Rᶜ A) (e : 0 < ε) : ∃ B, v.SmallDeficitClass B ∧ On Rᶜ B ∧ (v.const A → B = A) ∧
    ∀ᶠ β : Cell G in G.thin, ∀ᶠ T in v.fresh, dist (T.K v.pt β ⊔ v.Γ T B) (T.K v.pt β ⊔ A ⊓ T.space) ≤ T.unit * β.area * ε := by
  replace e : 0 < ε / 4 := by positivity
  obtain ⟨B, b, oB, c, d⟩ : ∃ B, v.SmallDeficitClass B ∧ On Rᶜ B ∧ (v.const A → B = A) ∧ dist B A < ε / 4 := by
    by_cases c : v.const A
    · exact ⟨A, v.smallDeficitClass_of_const c, o, fun _ => rfl, by rwa [dist_self]⟩
    obtain ⟨B, b, d⟩ := v.exists_smallDeficitClass_dist_lt a e
    obtain ⟨g, x, o⟩ := Maass.exists_perm_off r o B
    exact ⟨_, v.smallDeficitClass_perm b g, o, c.elim, by rwa [← x, (perm g).dist_eq, dist_comm]⟩
  refine ⟨B, b, oB, c, ?_⟩
  filter_upwards [(v.tendsto_acts_thin b.1).eventually_le_const e, S.thin_isCell] with β n s
  obtain ⟨D, w, h⟩ := v.excess_jets_sections_le_deficit s.small
  obtain ⟨w', k⟩ := SmallDeficitClass.exists_wide b D (mul_pos s.pos e)
  filter_upwards [v.fresh_mem, v.fresh_fits s.small, v.fresh_least w, v.fresh_least w', v.fresh_dom b.1, v.fresh_off A] with T m f l l' y x
  have i : v.Γ T B ⊔ (T.K v.pt β).pow Unit ≤ v.jets T β B := sup_le (v.Γ_le_jets m f y) (v.K_le_jets ..)
  have t := dist_triangle4 (v.Γ T B ⊔ (T.K v.pt β).pow Unit) (v.jets T β B) (T.mark v.pt β B) (T.mark v.pt β A)
  have := T.unit_pos
  have := s.pos
  grw [GaussianFoundations.dist_of_le i, ← excess_of_ge₂ i, h T m l y, v.dist_jets_mark m f y, S.dist_mark f _ y.2 x, n, d, mul_right_comm D, k T m l' y.2] at t
  simp only [Frame.mark, pow_unit, sup_comm (v.Γ T B)] at t; linarith

end SteinbergForms.Variety.Var
