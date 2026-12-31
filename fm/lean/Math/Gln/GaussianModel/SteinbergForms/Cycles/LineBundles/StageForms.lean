import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.StarSections
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.FieldExtension
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.Defs

noncomputable section
namespace SteinbergForms.Twigs.Stage
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open GaussianFoundations.Laurent (Op)
open scoped Pointwise

variable {G : DimGroup} {ι α a : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype a] {X : Stage G ι} {U : Set Site} {R : X.Roots}

variable (R) in
structure Roots.Forms extends SteinbergForms.Forms X.Big (ι × Fin 2) G.m where
  of {α : Type} [Fintype α] : X.Star α → Line
  const_eq : const = X.const
  field {L L' : Line} {f : Op X.Big} : f ∈ Hom L L' → X.field f.graph
  isLine {α : Type} [Fintype α] (t : X.Star α) : IsLine (of t)
  sites_of {α : Type} [Fintype α] (t : X.Star α) : sites (of t) = t.pad.sites
  width_of {α : Type} [Fintype α] (t : X.Star α) : width (of t) = fun s => t.width s.1 s.2
  mem_hom {α β : Type} [Fintype α] [Fintype β] {t : X.Star α} {s : X.Star β} {f : Op X.Big} :
    f ∈ Hom (of t) (of s) → ∀ n, (R n).length.IsBoundedAbove (f • t.gen.ops ∪ s.gen.ops) (widthVolume G (root n + s.width))
  forms_le {α : Type} [Fintype α] (t : X.Star α) : forms t.pad.ev t.pad.space ≤ Hom 1 (of t)
  of_empty (t : X.Star Empty) : of t = 1
  len_of {a b : Type} [Fintype a] [Fintype b] {κ : b → Type} [∀ j, Fintype (κ j)] {s : b → X.Star ι} {t : X.Star ι} {n : ℕ} {f : Matrix a b (Op X.Big)}
    {y : ∀ j, κ j → Op X.Big} : t.width = root n → (∀ p j, X.field (f p j).graph ∧ On t.pad.sitesᶜ (f p j).graph) →
      (∀ j, Disjoint (s j).pad.sites t.pad.sites ∧ (∀ q, y j q ∈ (s j).gen.ops) ∧ widthVolume G (root n + (s j).width) ≤ (R n).len (row (y j))) →
        len (fun j => of (s j) * of t) f = (R n).len (.of fun p (q : Σ j, κ j) => f p q.1 * y q.1 q.2)
  exists_sum (t : X.Star ι) {δ : ι × Fin 2 → ℝ} : (∀ s, 0 < δ s) → ∃ (r : ℕ) (x : Fin r → Op X.Big), (∀ k, x k ∈ t.gen.ops) ∧
    ∀ E, IsLine (of t * E) → δ ≤ width E → len (fun _ => E) (row x) = SteinbergForms.Forms.vol G.m (width (of t * E)) ∧
      ∀ f ∈ Hom 1 (of t * E), ∃ z : Fin r → Op X.Big, (∀ k, z k ∈ Hom 1 E) ∧ ∑ k, x k * z k = f
  spans {L : Line} {f : Op X.Big} : IsLine L → X.field f.graph → ∀ ε > 0, ∃ (n : ℕ) (E : Line) (h : Fin n → Op X.Big), IsLine E ∧
    (∀ k, h k ∈ Hom E L ∧ f * h k = 0) ∧ SteinbergForms.Forms.vol G.m (width L) ≤ len (fun _ : Unit => L) (row fun _ => f) + len (fun _ => E) (row h) + ε

def Star.down (t : X.Star α) : Gen X.K := t.exists_isStar.choose

theorem Star.down_spec (t : X.Star α) : IsStar X.twigs t.down t.width ∧ t.gen = X.upGen t.down := t.exists_isStar.choose_spec

def Roots.forms [X.Rooted] (𝒜 : R.base.Forms) : R.Forms where
  toForms := pushForms X.field.incl 𝒜.toForms
  of t := 𝒜.line t.down t.width
  const_eq := (congrArg (SubField.image _) 𝒜.const_eq).trans X.image_const
  field := by rintro _ _ _ ⟨f, -, rfl⟩; exact field_up f
  isLine t := 𝒜.isLine t.down_spec.1
  sites_of t := (𝒜.sites_line ..).trans (Star.sites_eq t.down_spec.2).symm
  width_of _ := 𝒜.width_line ..
  mem_hom {_ _ _ _ t s _} := by
    rintro ⟨f, m, rfl⟩ n κ _ z h
    have (q : κ) : ∃ y ∈ f • t.down.ops ∪ s.down.ops, X.up y = z q := by
      rw [t.down_spec.2, s.down_spec.2] at h
      obtain ⟨_, ⟨y, m, rfl⟩, e⟩ | ⟨y, m, e⟩ := h q
      exacts [⟨_, .inl ⟨y, m, rfl⟩, (X.up.map_mul ..).trans e⟩, ⟨y, .inr m, e⟩]
    choose y k e using this
    obtain rfl := funext e
    exact (𝒜.mem_hom t.down_spec.1 s.down_spec.1).1 m n k
  forms_le t z m := by
    classical
    obtain ⟨x, rfl⟩ := exists_up (Pad.field_of_mem m)
    refine ⟨x, ?_, rfl⟩
    change x ∈ 𝒜.Hom 1 _
    rw [← 𝒜.line_one, 𝒜.mem_hom ⟨Empty, inferInstance, Empty.elim, ⟨nofun, nofun⟩, by simp, by simp⟩ t.down_spec.1]
    exact fun n κ _ y h => (t.len_row_le_volumes_width_add (R n) (y := X.up ∘ y) fun q => (h q).elim (by simp +contextual [m, -Pad.prod_ev]) fun m =>
      t.mem_forms (Star.up_mem t.down_spec.2 m)).trans_eq (by rw [R.width])
  of_empty t := by
    have e : X.upGen t.down = X.upGen 1 := by rw [← t.down_spec.2]; simp [Star.gen]
    exact .trans (by rw [show t.down = 1 from Gen.ext congr(($e).sites) (up_injective.image_injective congr(($e).ops))]; rfl) 𝒜.line_one
  len_of {a b _ _ κ _ s t n f z} w o h := by
    choose g e using fun p j => exists_up (o p j).1
    obtain rfl : (Matrix.of g).map X.up = f := Matrix.ext e
    choose y m e using fun j => Star.exists_up_comp_eq (s j).down_spec.2 (h j).2.1
    obtain rfl := funext e
    simp only [Star.sites_eq (Star.down_spec _).2] at o h
    have := 𝒜.len_line (f := .of g) (w ▸ t.down_spec.1) (fun p j => by simpa using (o p j).2) fun j => ⟨(s j).down_spec.1, (h j).1, m j, (h j).2.2⟩
    simp only [← w, fun j => 𝒜.line_mul (s j).down_spec.1 t.down_spec.1 (h j).1] at this
    exact (len_push ..).trans (this.trans (congrArg (R n).len (Matrix.ext fun _ _ => X.up.map_mul ..)))
  exists_sum t _ p := by
    obtain ⟨r, x, m, h⟩ := 𝒜.exists_sum t.down_spec.1 p
    refine ⟨r, X.up ∘ x, fun k => Star.up_mem t.down_spec.2 (m k), fun E l w => ⟨(len_push X.field.incl _ _ (row x)).trans (h E l w).1, ?_⟩⟩
    rintro _ ⟨f, m, rfl⟩
    obtain ⟨z, n, rfl⟩ := (h E l w).2 f m
    exact ⟨X.up ∘ z, fun k => ⟨_, n k, rfl⟩, by simp; rfl⟩
  spans l m ε p := by
    obtain ⟨f, rfl⟩ := exists_up m
    obtain ⟨n, E, h, i, m, z, l⟩ := 𝒜.spans (row fun _ : Unit => f) (fun _ => l) ε p
    rw [← len_push X.field.incl, ← len_push X.field.incl 𝒜.toForms (fun _ => E) h, Fintype.sum_unique] at l
    exact ⟨n, E, X.up ∘ h (), i, fun k => ⟨⟨_, m () k, rfl⟩, by simpa [Matrix.mul_apply] using congr(X.up ($z () k))⟩, l⟩

theorem exists_wide (X : Stage G ι) {w : ι → Width} (p : 0 ≤ w) (u : U.Countable) : ∃ t : X.Star ι, t.width = w ∧ Disjoint U t.pad.sites :=
  (X.exists_star id p u).imp fun _ h => ⟨by simp only [Star.width, h.1, h.2.1, id, Finset.univ_sum_single], h.2.2⟩

namespace Roots.Forms
variable (𝒜 : R.Forms)

include 𝒜 in
theorem hasIsos : R.HasIsos := fun t s _ w u d =>
  have ⟨u, m, _, o⟩ := exists_iso _ (𝒜.isLine t) (𝒜.isLine s) (by simp only [𝒜.width_of, w]) u (by simpa only [𝒜.sites_of])
  ⟨u, u.isUnit, o, 𝒜.mem_hom m⟩

theorem exists_narrow {L : a → 𝒜.Line} {s : a → X.Star ι} {n} (u : U.Countable) (h : ∀ p, 𝒜.IsLine (L p) ∧ 𝒜.sites (L p) ⊆ U)
    (d : ∀ p, Disjoint U (s p).pad.sites) (w : ∀ p, 𝒜.width (L p) = fun k => root n k.1 k.2 + (s p).width k.1 k.2) :
    ∃ u : a → (Op X.Big)ˣ, (∀ p, On (U \ 𝒜.sites (L p))ᶜ (u p).1.graph) ∧
      (∀ p q, ∀ f ∈ 𝒜.Hom (L p) (L q), On U f.graph → u q * f * (u p)⁻¹.1 ∈ 𝒜.Hom (𝒜.of (s p)) (𝒜.of (s q))) ∧
      ∀ {b c : Type} [Fintype b] [Fintype c] {κ : c → Type} [∀ j, Fintype (κ j)] {p : c → a} {q : b → a} {f : Matrix b c (Op X.Big)} {y : ∀ j, κ j → Op X.Big},
        (∀ i j, f i j ∈ 𝒜.Hom (L (p j)) (L (q i)) ∧ On U (f i j).graph) →
        (∀ j, (∀ k, y j k ∈ (s (p j)).gen.ops) ∧ widthVolume G (root n + (s (p j)).width) ≤ (R n).len (row (y j))) →
          𝒜.len (L ∘ p) f = (R n).len (.of fun i (k : Σ j, κ j) => u (q i) * f i k.1 * (u (p k.1))⁻¹.1 * y k.1 k.2) := by
  obtain ⟨N, l, wn, dn⟩ := exists_line 𝒜.toLines (fun k => -root n k.1 k.2) u
  have ln (p) := 𝒜.isLine_mul.2 ⟨(h p).1, l, dn.mono_left (h p).2⟩
  choose v m m' o using fun p => exists_iso (U := U \ 𝒜.sites (L p)) _ (ln p) (𝒜.isLine (s p)) (by ext; simp [𝒜.width_mul, 𝒜.width_of, w, wn])
    (u.mono Set.sdiff_subset) (by rw [𝒜.sites_mul, 𝒜.sites_of]; sites [d p])
  have hom (p q f) (k : f ∈ 𝒜.Hom (L p) (L q)) (o : On U f.graph) :=
    𝒜.comp_mem (𝒜.comp_mem (m q) ((𝒜.twist_mem (ln p) (ln q) (On.compl o dn.symm)).2 k)) (m' p)
  refine ⟨v, o, hom, fun {b c _ _ κ _ p q f y} k g => ?_⟩
  obtain ⟨V, cv, ov⟩ := exists_on_family (v · |>.1.graph)
  obtain ⟨t, wt, dt⟩ := X.exists_wide (fun j => (root_pos n j).le) (((u.union (𝒜.countable N)).union cv).union (Set.countable_iUnion (s · |>.pad.countable)))
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at dt
  rw [← 𝒜.sites_of t] at dt
  have nt := 𝒜.isLine_mul.2 ⟨l, 𝒜.isLine t, dt.1.1.2⟩
  have du : Disjoint U (𝒜.sites (N * 𝒜.of t)) := 𝒜.sites_mul .. ▸ dn.union_right dt.1.1.1
  obtain ⟨e, i, i', oe⟩ := exists_iso _ 𝒜.isLine_one nt
    ((left_eq_add.1 (one_mul (1 : 𝒜.Line) ▸ 𝒜.width_mul 1 1 :)).trans (by ext; simp [𝒜.width_mul, 𝒜.width_of, wt, wn])) u (by rwa [𝒜.sites_one, Set.empty_union])
  have iso (p) : (v p * e).1 ∈ 𝒜.Hom (L p) (𝒜.of (s p) * 𝒜.of t) ∧ (v p * e)⁻¹.1 ∈ 𝒜.Hom (𝒜.of (s p) * 𝒜.of t) (L p) := by
    have l₁ : 𝒜.IsLine (1 * L p) := (one_mul (L p)).symm ▸ (h p).1
    have l₂ := 𝒜.isLine_mul.2 ⟨nt, (h p).1, du.symm.mono_right (h p).2⟩
    have l₃ := 𝒜.isLine_mul.2 ⟨𝒜.isLine (s p), 𝒜.isLine t, 𝒜.sites_of (s p) ▸ dt.2 p⟩
    replace oe : On (𝒜.sites (L p))ᶜ e.1.graph := On.mono oe (by simpa using (h p).2)
    replace i := And.intro ((𝒜.twist_mem l₁ l₂ oe).2 i) ((𝒜.twist_mem l₂ l₁ (op_inv oe)).2 i')
    rw [mul_comm (N * _), ← mul_assoc] at i l₂; rw [one_mul] at i
    have o := On.compl (ov p) dt.1.2.symm
    exact ⟨𝒜.comp_mem ((𝒜.twist_mem l₂ l₃ o).2 (m p)) i.1, 𝒜.comp_mem i.2 ((𝒜.twist_mem l₃ l₂ (op_inv o)).2 (m' p))⟩
  rw [𝒜.sites_of] at dt
  refine ((len_conj _ (fun i j => (k i j).1) (iso <| p ·) (fun i => (iso (q i)).1)).symm.trans (congrArg _ (Matrix.ext fun i j => ?_))).trans
    (𝒜.len_of (f := .of fun i j => v (q i) * f i j * (v (p j))⁻¹.1) wt (fun i j => ⟨𝒜.field (hom _ _ _ (k i j).1 (k i j).2),
      op_mul (op_mul (On.compl (ov _) dt.1.2.symm) (On.compl (k i j).2 dt.1.1.1.symm)) (op_inv (On.compl (ov _) dt.1.2.symm))⟩) fun j => ⟨dt.2 _, g j⟩)
  simp [mul_assoc, (commute (k i j).2 oe).symm.left_comm]

end Roots.Forms
end SteinbergForms.Twigs.Stage
