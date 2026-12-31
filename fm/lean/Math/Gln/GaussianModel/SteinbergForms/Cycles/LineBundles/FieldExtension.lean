import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.OperatorMatrices
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundleForms

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
open GaussianFoundations.Laurent (Op)

variable {K K' : Lin} [Tensor K] [Tensor K'] {σ a b c : Type} [Fintype σ] [Fintype a] [Fintype b] [Fintype c] {m : ℕ} {U : Set Site}

set_option linter.unusedSectionVars false

theorem image_eq (f : Matrix a b (Op K)) : Forms.image f = (mat f).range := by
  classical
  have h (j v) : v ∈ (inter fun i => (f i j).graph.comap (.pull (Sum.map id fun _ => i)) : K.Sub (Unit ⊕ a)).map .snd ↔ ∃ z, (f · j z) = v := by
    rw [mem_map_snd]; simp only [Lin.Sub.Rel, mem_inter, Lin.Sub.mem_comap]; simp [mem_iff_rel, Laurent.exists_unit_fun, funext_iff]
  refine le_antisymm (Finset.sup_le fun j _ v m => ?_) (Lin.Map.image_le_iff.2 fun z _ => Lin.Map.mem_preimage.2 ?_)
  · obtain ⟨z, rfl⟩ := (h ..).1 m
    exact Lin.Map.mem_image.2 ⟨Pi.single j z, trivial, funext (mat_single _ _ _)⟩
  rw [show mat f z = ∑ j, (f · j (z j)) by ext; simp]
  exact sum_mem fun j m => (Finset.le_sup_of_le m le_rfl : _ ≤ Forms.image f) ((h j _).2 ⟨_, rfl⟩)

theorem exists_line (𝒜 : Lines K σ) (w) (u : U.Countable) : ∃ N, 𝒜.IsLine N ∧ 𝒜.width N = w ∧ Disjoint U (𝒜.sites N) :=
  have ⟨N, l, w⟩ := 𝒜.exists_line w; have ⟨g, d⟩ := Site.exists_disjoint (𝒜.countable N) u
  ⟨_, 𝒜.isLine_smul g l, (𝒜.width_smul ..).trans w, by rwa [𝒜.sites_smul]⟩

theorem smul_op {g : Equiv.Perm Site} {x : Op K} (o : On U x.graph) (h : ∀ s ∈ U, g s = s) : g • x = x := Op.graph_inj.1 (by simpa using On.fixed o h)

theorem exists_move {α β : Type*} [Countable α] [Countable β] {S : Set Site} {x : α → Op K} (u : U.Countable) (s : S.Countable) (d : Disjoint U S)
    (o : ∀ a, On Uᶜ (x a).graph) (y : β → Op K) : ∃ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) ∧ (∀ a, g • x a = x a) ∧ ∀ b, On Uᶜ (g • y b).graph := by
  obtain ⟨W, l, w, o⟩ := On.exists_countable_family o
  obtain ⟨Z, z, q⟩ := exists_on_family (y · |>.graph)
  obtain ⟨g, e, j⟩ := exists_perm_disjoint (s.union w) z u (by sites)
  exact ⟨g, fun _ m => e _ (.inl m), fun a => smul_op (On.inr (o a)) e, fun b => by simpa using On.compl (On.image (q b) g) j⟩

theorem exists_iso (𝒜 : Lines K σ) {L L'} (h : 𝒜.IsLine L) (h' : 𝒜.IsLine L') (w : 𝒜.width L = 𝒜.width L') (u : U.Countable)
    (d : Disjoint U (𝒜.sites L ∪ 𝒜.sites L')) : ∃ u : (Op K)ˣ, u.1 ∈ 𝒜.Hom L L' ∧ u⁻¹.1 ∈ 𝒜.Hom L' L ∧ On Uᶜ u.1.graph := by
  obtain ⟨f, m, i⟩ := 𝒜.exists_unit h h' w.le
  obtain ⟨Z, z, o⟩ := exists_on f.graph
  obtain ⟨g, e, j⟩ := exists_perm_disjoint ((𝒜.countable L).union (𝒜.countable L')) z u d
  obtain ⟨v, k⟩ : IsUnit (g • f) := i.map (Op.mapHom _)
  replace m := 𝒜.smul_mem g m
  rw [𝒜.smul_eq fun _ m => e _ (.inl m), 𝒜.smul_eq fun _ m => e _ (.inr m), ← k] at m
  obtain ⟨r, n, q⟩ := 𝒜.regular m w
  exact ⟨v, m, by simpa [← Units.mul_eq_one_iff_inv_eq.1 ((Units.mul_left_inj v).1 (q.trans (one_mul _).symm))] using n, by simpa [k] using On.compl (On.image o g) j⟩

theorem len_conj (𝒜 : Forms K σ m) {L E : b → 𝒜.Line} {L' E' : a → 𝒜.Line} {f : Matrix a b (Op K)} {u : b → (Op K)ˣ} {v : a → (Op K)ˣ} (h : 𝒜.IsMap L L' f)
    (x : ∀ j, (u j).1 ∈ 𝒜.Hom (L j) (E j) ∧ (u j)⁻¹.1 ∈ 𝒜.Hom (E j) (L j)) (y : ∀ i, (v i).1 ∈ 𝒜.Hom (L' i) (E' i)) :
    𝒜.len E (.of fun i j => v i * f i j * (u j)⁻¹.1) = 𝒜.len L f := by
  classical
  have le {L L' E E'} {f g : Matrix a b (Op K)} (u : b → Op K) (v : a → Op K) (h : 𝒜.IsMap L L' f) (k : 𝒜.IsMap E E' g) (x : ∀ j, u j ∈ 𝒜.Hom (E j) (L j))
      (e : ∀ i j, g i j = v i * f i j * u j) : 𝒜.len E g ≤ 𝒜.len L f := by
    obtain rfl : g = Matrix.diagonal v * (f * Matrix.diagonal u) := by ext1; simp [e, mul_assoc]
    exact (𝒜.len_left (L' := L') (fun i j => by simpa using 𝒜.comp_mem (h i j) (x j)) k).trans (𝒜.len_right (fun i j => by by_cases e : i = j <;> simp [e, x]) h)
  have k : 𝒜.IsMap E E' (.of fun i j => v i * f i j * (u j)⁻¹.1) := fun i j => 𝒜.comp_mem (𝒜.comp_mem (y i) (h i j)) (x j).2
  exact (le _ (v ·) h k (x · |>.2) fun _ _ => rfl).antisymm (le _ (fun i => (v i)⁻¹.1) k h (x · |>.1) (by simp [mul_assoc]))

section
variable (j : SitedFieldEmbedding K K') {x : Op K}

def push : Op K →+* Op K' := Op.mapHom j.toHom

@[simp] theorem graph_push : (push j x).graph = j x.graph := by simp [push]

@[simp] theorem range_push : (push j x).range = j x.range := by simp [push]

@[simp] theorem norm_push : ‖push j x‖ = ‖x‖ := by simp [← Op.rk_range]

theorem push_smul (g : Equiv.Perm Site) : push j (g • x) = g • push j x := Op.graph_inj.1 (by simp)

theorem push_injective : Function.Injective (push j) := fun _ _ h => by simpa using congr(($h).graph)

theorem exists_push {z : Op K'} {A} (e : j A = z.graph) : ∃ x : Op K, x.graph = A ∧ push j x = z := by
  refine ((Op.exists_graph (Γ := A)).2 ?_).imp fun x k => ⟨k, Op.graph_inj.1 (by rwa [graph_push, k])⟩
  constructor <;> apply j.toEmb.eq_iff.1 <;> simp only [Hom.map_map, Hom.map_comap, e] <;> simp

theorem matrixRank_map_push (f : Matrix a b (Op K)) : marking₂ (f.map (push j)) = marking₂ f := matrixRank_map f j.toEmb

variable [Complete K]

def pushLines (𝒜 : Lines K σ) : Lines K' σ where
  __ := 𝒜
  const := 𝒜.const.image j
  Hom L L' := (𝒜.Hom L L').map (push j)
  rich := 𝒜.rich.image j
  const_mem h := by
    rintro ⟨_, c, e⟩ o
    obtain ⟨x, rfl, rfl⟩ := exists_push j e
    exact ⟨x, 𝒜.const_mem h c (by simpa using o), rfl⟩
  comp_mem := by rintro _ _ _ _ _ ⟨g, m, rfl⟩ ⟨f, n, rfl⟩; exact ⟨_, 𝒜.comp_mem m n, (push j).map_mul ..⟩
  smul_mem g := by rintro ⟨f, m, rfl⟩; exact ⟨_, 𝒜.smul_mem g m, push_smul ..⟩
  twist_mem h k o := exists_congr fun _ => and_congr_left fun e => 𝒜.twist_mem h k (by simpa [← e] using o)
  exists_unit h k w := have ⟨f, m, u⟩ := 𝒜.exists_unit h k w; ⟨_, ⟨f, m, rfl⟩, u.map (push j)⟩
  regular := by rintro _ _ _ ⟨f, m, rfl⟩ w; obtain ⟨g, m, e⟩ := 𝒜.regular m w; exact ⟨_, ⟨g, m, rfl⟩, by simpa using congr(push j $e)⟩
  width_le := by rintro _ _ _ ⟨f, m, rfl⟩ n; exact 𝒜.width_le m (by rintro rfl; simp at n)

theorem exists_of_isMap {𝒜 : Lines K σ} {L : b → 𝒜.Line} {L' : a → 𝒜.Line} {f} (h : (pushLines j 𝒜).IsMap L L' f) :
    ∃ g, 𝒜.IsMap L L' g ∧ g.map (push j) = f := by
  choose g m e using h; exact ⟨g, m, Matrix.ext e⟩

private theorem back (f : Matrix a b (Op K)) : (f.map (push j)).map (Function.invFun (push j)) = f :=
  Matrix.ext fun _ _ => Function.leftInverse_invFun (push_injective j) _

def pushForms [IsRich K] (𝒜 : Forms K σ m) : Forms K' σ m where
  toLines := pushLines j 𝒜.toLines
  len L f := 𝒜.len L (f.map (Function.invFun (push j)))
  len_left {_ _ _ _ _ _ _ _ _ _ g} h k := by
    obtain ⟨⟨f, x, rfl⟩, f', y, e⟩ := And.intro (exists_of_isMap j h) (exists_of_isMap j k)
    obtain ⟨s, m, z⟩ := exists_section (f := mat f) rich_top trivial
    obtain ⟨s, rfl, -⟩ := exists_mat m
    replace z : f * (s * f) = f := mat_injective (by simp only [mat_mul]; exact Lin.Map.ext fun v => z _ (Lin.Map.mem_image.2 ⟨v, trivial, rfl⟩))
    replace z : f' * s * f = f' := Matrix.map_injective (push_injective j) (by simp only [Matrix.mul_assoc, Matrix.map_mul (L := f'), e, ← Matrix.map_mul (L := f), z])
    rw [← e, back, back]; rw [← z] at y ⊢; exact 𝒜.len_left x y
  len_right h k := by
    obtain ⟨⟨f, x, rfl⟩, g, y, rfl⟩ := And.intro (exists_of_isMap j h) (exists_of_isMap j k)
    rw [← Matrix.map_mul, back, back]; exact 𝒜.len_right x y
  len_blocks h k l := by
    obtain ⟨⟨f, x, rfl⟩, ⟨g, y, rfl⟩, _, z, rfl⟩ := And.intro (exists_of_isMap j h) (And.intro (exists_of_isMap j k) (exists_of_isMap j l))
    simpa only [Matrix.fromBlocks_map, ← Matrix.map_zero _ (push j).map_zero, back] using! 𝒜.len_blocks x y z
  len_smul g h := by
    obtain ⟨f, x, rfl⟩ := exists_of_isMap j h
    rw [back, show (f.map (push j)).map (g • ·) = (f.map (g • ·)).map (push j) by ext1; simp [push_smul], back]; exact 𝒜.len_smul g x
  len_const h := by
    rintro ⟨_, c, e⟩ o s t q
    obtain ⟨⟨f, x, rfl⟩, z, rfl, rfl⟩ := And.intro (exists_of_isMap j h) (exists_push j e)
    rw [back, show (f.map (push j)).map (push j z * ·) = (f.map (z * ·)).map (push j) by ext1; simp, back, norm_push]
    exact 𝒜.len_const x c (by simpa using o) s t (by simpa using q)
  len_le h w := by obtain ⟨f, x, rfl⟩ := exists_of_isMap j h; rw [back, image_eq, ← marking₂, matrixRank_map_push, marking₂, ← image_eq]; exact 𝒜.len_le x w
  le_len h w := by obtain ⟨f, x, rfl⟩ := exists_of_isMap j h; rw [back, image_eq, ← marking₂, matrixRank_map_push, marking₂, ← image_eq]; exact 𝒜.le_len x w
  exists_regular L h w := have ⟨U, x, k, d, e⟩ := 𝒜.exists_regular L h w
    ⟨U, push j ∘ x, fun i => ⟨(k i).1, (k i).2.1, by simpa using (k i).2.2.1, ⟨_, (k i).2.2.2.1, rfl⟩, (k i).2.2.2.2.map _⟩, d,
      fun s => back j (.of fun (_ : Unit) (i : s) => x i) ▸ e s⟩
  exists_kernel l h ε p := by
    obtain ⟨f, x, rfl⟩ := exists_of_isMap j h
    obtain ⟨n, E, g, i, y, z, l⟩ := 𝒜.exists_kernel l x ε p
    exact ⟨n, E, g.map (push j), i, fun p q => ⟨_, y p q, rfl⟩, by simp [← Matrix.map_mul, z], by rwa [back, back]⟩
  exists_limit {_ _ z} w V h := by
    choose y m e using h
    obtain rfl := funext e
    choose n o using fun k => (eventually_imp_distrib_left.2 (id (α := ∀ᶠ n in atTop, On (V k) (push j (y n) - w k).graph))).exists
    obtain ⟨x, m, l⟩ := 𝒜.exists_limit (y ∘ n) V m
    refine ⟨_, ⟨x, m, rfl⟩, fun k h => ?_⟩
    have := (j.on_iff ..).2 (l k (h.mono fun _ q => by rw [← j.on_iff, ← graph_push, map_sub]; simpa using op_sub q (o k h)))
    rw [← graph_push] at this; simpa using op_add this (o k h)
  exists_lift h k u l := by
    obtain ⟨⟨g, x, rfl⟩, f, y, rfl⟩ := And.intro (exists_of_isMap j h) (exists_of_isMap j k)
    simp only [← Matrix.fromCols_map, back] at l
    obtain ⟨z, m, rfl⟩ := 𝒜.exists_lift x y u l
    exact ⟨z.map (push j), fun p q => ⟨_, m p q, rfl⟩, Matrix.map_mul.symm⟩
  exists_onto h p q := have ⟨n, y, m, l⟩ := 𝒜.exists_onto h p q
    ⟨n, push j ∘ y, fun i => ⟨_, m i, rfl⟩, fun E i w o => (congrArg _ (back j (row y))).trans (l E i w (by simpa using! o))⟩
  exists_factor h p q := by
    rintro ⟨f, m, rfl⟩
    obtain ⟨n, y, z, k, rfl⟩ := 𝒜.exists_factor h p q m
    exact ⟨n, push j ∘ y, push j ∘ z, fun i => ⟨⟨_, (k i).1, rfl⟩, by simpa using! (k i).2.1, _, (k i).2.2, rfl⟩, by simp⟩

theorem len_push [IsRich K] (𝒜 : Forms K σ m) (L) (f : Matrix a b (Op K)) : (pushForms j 𝒜).len L (f.map (push j)) = 𝒜.len L f := congrArg _ (back j f)

end
end SteinbergForms.Twigs
