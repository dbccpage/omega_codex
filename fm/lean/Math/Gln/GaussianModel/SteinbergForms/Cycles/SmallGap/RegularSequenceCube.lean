import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.TwistedSplitQuotients
import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.CubeHomology
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.ApproximateDiagramChase

noncomputable section
namespace SteinbergForms.Cycle.Small
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
open GaussianFoundations.Laurent (Op)
open SteinbergForms.Twigs (mat mat_mul mat_apply op_mul op_sum op_one op_zero op_sub op_add op_neg)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι α β : Type} [MulAction G P] [Fintype ι] [Fintype α] [Fintype β]
  {S : Variety Ω G P} {F : S.Ground} {𝒜 : FormsOn K ι F} {A U V : Set Site} {E E' : 𝒜.Line}
set_option linter.unusedSectionVars false
variable {n : ℕ} {u : Fin n → ι × Fin 2 → ℝ} {s t : Finset (Fin n)} {c : Fin n} {R : Real 𝒜} {z : Op K}

variable (G ι) in
def dim : ℕ := G.m * Fintype.card (ι × Fin 2)

structure Colours (𝒜 : FormsOn K ι F) (A : Set Site) (u : Fin n → ι × Fin 2 → ℝ) where
  L : Fin n → 𝒜.Line
  x : Fin n → Op K
  zone : Fin n → Set Site
  X : Finset (Fin n) → Op K
  nef : 0 ≤ u
  width : ∀ i, 𝒜.width (L i) = u i
  isLine : ∀ i, 𝒜.IsLine (L i)
  countable : ∀ i, (zone i).Countable
  off : ∀ i, Disjoint A (zone i)
  disjoint : Pairwise fun i j => Disjoint (zone i) (zone j)
  sites : ∀ i, 𝒜.sites (L i) ⊆ zone i
  on : ∀ i, On (zone i) (x i).graph
  mem : ∀ i, x i ∈ 𝒜.Hom 1 (L i)
  unit : ∀ i, IsUnit (x i)
  empty : X ∅ = 1
  insert : ∀ {c s}, c ∉ s → X (insert c s) = X s * x c
  len : ∀ (s : Finset (Fin n)) E, 𝒜.IsLine E → 0 ≤ 𝒜.width E → (∀ i ∈ s, Disjoint (zone i) (𝒜.sites E)) →
    Forms.vol G.m (𝒜.width E + ∑ i ∈ s, u i) - 𝒜.len (fun i : s => E * ∏ j ∈ s.erase i, L j) (.of fun (_ : Unit) i => x i) =
      ∑ t ∈ s.powerset, (-1) ^ (s \ t).card * Forms.vol G.m (𝒜.width E + ∑ i ∈ t, u i)

theorem range_row (f : Matrix Unit α (Op Ω)) : (mat f).range = Finset.univ.sup fun j => (f () j).range :=
  eq_of_forall_ge_iff fun B => by simpa [Unique.forall_iff] using Twigs.range_le_pow (f := f) (B := B)

theorem sites_prod (L : Fin n → 𝒜.Line) : 𝒜.sites (∏ i ∈ s, L i) = ⋃ i ∈ s, 𝒜.sites (L i) := by
  induction s using Finset.induction <;> simp [*, 𝒜.sites_one, 𝒜.sites_mul]

theorem isLine_prod {L : Fin n → 𝒜.Line} (l : ∀ i, 𝒜.IsLine (L i)) (d : Pairwise fun i j => Disjoint (𝒜.sites (L i)) (𝒜.sites (L j))) : 𝒜.IsLine (∏ i ∈ s, L i) := by
  induction s using Finset.induction with
  | empty => exact 𝒜.isLine_one
  | insert c s k i => rw [Finset.prod_insert k, 𝒜.isLine_mul, sites_prod]; exact ⟨l c, i, Set.disjoint_iUnion₂_right.2 fun _ _ => d (by grind)⟩

theorem nonempty_colours (a : A.Countable) (p : 0 ≤ u) : Nonempty (Colours 𝒜 A u) := by
  obtain ⟨V, h, d⟩ := exists_disjoint (p := fun i V => ∃ L, 𝒜.IsLine L ∧ 𝒜.width L = u i ∧ 𝒜.sites L = V)
    (fun i R r => have ⟨L, l, w, d⟩ := 𝒜.exists_apart (u i) r; ⟨_, 𝒜.countable L, d.symm, L, l, w, rfl⟩) a
  choose _ _ L l w e using h; obtain rfl := funext e
  obtain ⟨V, x, k, d, len⟩ := 𝒜.exists_regular L (isLine_prod l d) fun i => w i ▸ p i
  choose c sub on mem unit using k
  obtain ⟨g, o⟩ := Site.exists_disjoint (Set.countable_iUnion c) a
  have comm (s : Finset (Fin n)) : (s : Set (Fin n)).Pairwise fun i j => Commute (g • x i) (g • x j) := fun i _ j _ n =>
    (Twigs.commute (on i) (On.mono (on j) (d n).subset_compl_left)).map (MulSemiringAction.toRingHom _ _ g)
  refine ⟨(g • L ·), (g • x ·), (g '' V ·), fun s => s.noncommProd _ (comm s), p, fun i => (𝒜.width_smul ..).trans (w i), fun i => 𝒜.isLine_smul g (l i), fun i => (c i).image g,
    fun i => o.mono_right (Set.image_mono (Set.subset_iUnion V i)), fun i j n => Set.disjoint_image_of_injective g.injective (d n), fun i => 𝒜.sites_smul .. ▸ Set.image_mono (sub i),
    fun i => by rw [Op.graph_smul]; exact On.image (on i) g, fun i => by simpa using 𝒜.smul_mem g (mem i), fun i => (unit i).map (MulSemiringAction.toRingHom _ _ g), rfl,
    fun k => Finset.noncommProd_insert_of_notMem' _ _ _ _ k, fun s E h q r => ?_⟩
  obtain ⟨E, rfl⟩ := MulAction.surjective g E
  replace h : 𝒜.IsLine E := by simpa using 𝒜.isLine_smul g⁻¹ h
  simp only [𝒜.width_smul, 𝒜.sites_smul, Set.disjoint_image_iff g.injective] at q r ⊢
  have := len s E h q r; simp only [w] at this; rw [← this]; congr 1
  refine .trans (by congr 1; ext; simp [Finset.smul_prod']) (𝒜.len_smul (L' := fun _ => E * ∏ j ∈ s, L j) g fun _ i => ?_)
  have z : Disjoint (V i) (𝒜.sites (E * ∏ j ∈ s.erase i, L j)) := by
    rw [𝒜.sites_mul, sites_prod]; exact (r i i.2).union_right (Set.disjoint_iUnion₂_right.2 fun j _ => (d (by grind)).mono_right (sub j))
  simpa only [one_mul, mul_left_comm (L i), Finset.mul_prod_erase _ _ i.2, Matrix.of_apply] using twist_mem (mem i) (𝒜.isLine_mul.2 ⟨h, isLine_prod l fun i j n => (d n).mono (sub i) (sub j),
    by rw [sites_prod]; exact Set.disjoint_iUnion₂_right.2 fun j m => (r j (Finset.mem_of_mem_erase m)).symm.mono_right (sub j)⟩)
    (z.mono_left (by simpa [𝒜.sites_one] using sub i)) (On.mono (on i) z.subset_compl_right)

namespace Colours
variable (C : Colours 𝒜 A u)

def line (s : Finset (Fin n)) : 𝒜.Line := ∏ i ∈ s, C.L i

theorem isLine_line : 𝒜.IsLine (C.line s) := isLine_prod C.isLine fun i j n => (C.disjoint n).mono (C.sites i) (C.sites j)
theorem width_line : 𝒜.width (C.line s) = ∑ i ∈ s, u i := by
  unfold line; induction s using Finset.induction <;> simp [*, 𝒜.width_mul, C.width]; simpa using 𝒜.width_mul 1 1
theorem off_line (d : ∀ i ∈ s, Disjoint V (C.zone i)) : Disjoint V (𝒜.sites (C.line s)) :=
  sites_prod C.L ▸ Set.disjoint_iUnion₂_right.2 fun i m => (d i m).mono_right (C.sites i)
theorem on_X (l : ∀ i ∈ s, C.zone i ⊆ V) : On V (C.X s).graph := by
  induction s using Finset.induction with
  | empty => simp [C.empty]
  | insert c s k i => rw [Finset.forall_mem_insert] at l; exact C.insert k ▸ op_mul (i l.2) (On.mono (C.on c) l.1)
theorem unit_X : IsUnit (C.X s) := by induction s using Finset.induction <;> simp [*, C.empty, C.insert, IsUnit.mul, C.unit]
theorem commute (o : On A z.graph) : Commute z (C.X s) := Twigs.commute o (C.on_X fun i _ => (C.off i).subset_compl_left)

theorem X_compl (k : c ∉ s) : C.X sᶜ = C.X (Insert.insert c s)ᶜ * C.x c := by rw [← C.insert (by simp)]; congr 1; grind [Finset.mem_compl]

theorem ample (h : Ample V E) (l : 𝒜.sites E ⊆ A) (v : V ⊆ A) : Ample V (E * C.line s) :=
  ⟨𝒜.isLine_mul.2 ⟨h.isLine, C.isLine_line, C.off_line fun i _ => (C.off i).mono_left l⟩,
    fun a => by rw [𝒜.width_mul, C.width_line]; exact add_pos_of_pos_of_nonneg (h.pos a) (Finset.sum_nonneg (fun i _ => C.nef i) a),
    𝒜.sites_mul .. ▸ h.off.union_right (C.off_line fun i _ => (C.off i).mono_left v)⟩

structure Over (R : Real 𝒜) (E : 𝒜.Line) : Prop where
  sites : 𝒜.sites E ⊆ A
  mem : ∀ s, E * C.line s ∈ R.lines
  zone : ∀ i, C.zone i ⊆ R.U

theorem large (h : Ample V E) (l : 𝒜.sites E ⊆ A) (v : V ⊆ A) : ∀ᶠ R in large 𝒜 V, C.Over R E := by
  filter_upwards [eventually_all.2 fun s => (C.ample (s := s) h l v).large, eventually_all.2 fun i => large_subset (C.countable i) ((C.off i).mono_left v)]
    with R a b using ⟨l, a, b⟩

def corner (R : Real 𝒜) (E : 𝒜.Line) (s : Finset (Fin n)) : Ω.Sub Unit := (R.op (E * C.line s) (E * C.line .univ) (C.X sᶜ)).range

variable {C}

namespace Over
variable (h : C.Over R E)
include h

theorem step (k : c ∉ s) (m : z ∈ 𝒜.Hom 1 (C.L c)) (o : On (𝒜.sites E ∪ ⋃ i ≠ c, C.zone i)ᶜ z.graph) (r : On R.U z.graph) :
    R.Form (E * C.line s) (E * C.line (Insert.insert c s)) z := ⟨h.mem _, h.mem _, by
  have l : 𝒜.sites (E * C.line s) ⊆ 𝒜.sites E ∪ ⋃ i ≠ c, C.zone i := by
    rw [𝒜.sites_mul, line, sites_prod]; exact Set.union_subset_union_right _ (Set.iUnion₂_mono' fun i m => ⟨i, by grind, C.sites i⟩)
  simpa only [one_mul, line, Finset.prod_insert k, mul_left_comm E] using twist_mem m (R.isLine _ (h.mem s)) (by
    rw [𝒜.sites_one, Set.empty_union, 𝒜.sites_mul]
    exact (((C.off c).symm.mono_right h.sites).union_right (C.off_line fun i _ => C.disjoint (by grind))).mono_left (C.sites c)) (On.mono o (Set.compl_subset_compl.2 l)), r⟩

theorem on_x : On (𝒜.sites E ∪ ⋃ i ≠ c, C.zone i)ᶜ (C.x c).graph :=
  have d : Disjoint (⋃ i ≠ c, C.zone i) (C.zone c) := Set.disjoint_iUnion₂_left.2 fun _ n => C.disjoint n
  On.mono (C.on c) (((C.off c).mono_left h.sites).union_left d).subset_compl_left

theorem form_x (k : c ∉ s) : R.Form (E * C.line s) (E * C.line (Insert.insert c s)) (C.x c) := h.step k (C.mem c) h.on_x (On.mono (C.on c) (h.zone c))

theorem form (s) : R.Form (E * C.line s) (E * C.line .univ) (C.X sᶜ) := by
  obtain ⟨s, rfl⟩ := compl_surjective s; rw [compl_compl]
  induction s using Finset.induction with
  | empty => simpa [C.empty] using Real.form_one (h.mem _)
  | insert c s k i => rw [C.insert k]; exact i.mul (by convert h.form_x (c := c) (s := (Insert.insert c s)ᶜ) (by simp); grind [Finset.mem_compl])

variable [Fact 𝒜.Tied]

theorem rk_sub (l : t ⊆ s) : rk (C.corner R E s) - rk (cut (C.corner R E) s t) =
    R.sec.scale * ∑ v ∈ t.powerset, (-1) ^ (t \ v).card * Forms.vol G.m (𝒜.width E + ∑ i ∈ s \ t, u i + ∑ i ∈ v, u i) := by
  have k := C.len t _ (R.isLine _ (h.mem (s \ t))) (fun a => ((Real.ample (h.mem _)).pos a).le) fun i m =>
    𝒜.sites_mul .. ▸ ((C.off i).symm.mono_right h.sites).union_right (C.off_line fun j _ => C.disjoint (by grind))
  have e (i : t) : E * C.line (s \ t) * ∏ j ∈ t.erase i, C.L j = E * C.line (s.erase i) := by
    rw [mul_assoc, line, ← Finset.prod_union (Finset.sdiff_disjoint.mono_right (Finset.erase_subset ..))]; congr 2; grind
  rw [𝒜.width_mul, width_line, add_assoc, Finset.sum_sdiff l] at k; simp only [e] at k
  have m := Real.mat_diagonal fun _ : Unit => h.form s
  have row : R.Mat (fun i : t => E * C.line (s.erase i)) (fun _ : Unit => E * C.line s) (.of fun _ i => C.x i) :=
    ⟨fun _ => h.mem _, fun _ => h.mem _, fun _ i => by simpa [l i.2] using h.form_x (Finset.notMem_erase i.1 s)⟩
  have inj {Z} (z : Z ≤ R.space fun _ => E * C.line s) :
      rk ((R.map (fun _ => E * C.line s) (fun _ => E * C.line .univ) (.diagonal fun _ : Unit => C.X sᶜ)).image Z) = rk Z := by
    rw [Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, sub_eq_self, rk_eq_zero, eq_bot_iff]
    exact fun v i => Lin.Sub.mem_bot.2 (m.injOn C.unit_X (z i.1) (zero_mem _) (by simpa using i.2))
  rw [← k, mul_sub, ← row.rk_range, ← inj (Z := Lin.Map.range _) (image_le_iff.2 fun v _ => mem_preimage.2 (row.mem v))]; congr 1
  · have := inj le_rfl; rw [m.image, R.rk_space m.1] at this; simpa [Real.map, corner, 𝒜.width_mul, width_line] using this
  rw [← Lin.Map.image_comp, show Lin.Map.comp _ _ = _ from Lin.Map.ext (row.map_mul m), ← Lin.Map.range, Real.map, range_row, cut, ← Finset.sup_attach]; congr 2; ext1 i
  simp [corner, C.X_compl (Finset.notMem_erase i.1 s), l i.2, -Finset.compl_erase]

theorem isCube : IsCube (C.corner R E) (dim G ι) := by
  have mono : Monotone (C.corner R E) := Finset.monotone_iff_forall_le_insert.2 fun s c k => by
    rw [corner, C.X_compl k, (h.form _).op_mul (h.form_x k)]; exact Op.range_mul_le
  have e {s} {l : List (Fin n)} (d : l.Nodup) (j : l.toFinset ⊆ s) := (h.rk_sub j).trans (congrArg _ (Round.difference_eq (Forms.vol G.m) u d _).symm)
  refine ⟨mono, fun {s t c} j k => ?_, fun {s t} j k => ?_⟩
  · obtain ⟨l, d, rfl⟩ := t.exists_list_nodup_eq
    have a₁ := e d j; have a₂ := e d (j.trans (Finset.subset_insert c s))
    have a₃ := e (s := Insert.insert c s) (d.cons (a := c) fun m => k (j (by simpa))) (by simpa using Finset.insert_subset_insert c j)
    rw [List.toFinset_cons, cut_insert, Finset.erase_insert k, show Insert.insert c s \ Insert.insert c l.toFinset = s \ l.toFinset by grind] at a₃
    rw [Finset.insert_sdiff_of_notMem _ (by grind), Finset.sum_insert (by grind), add_comm (u c), ← add_assoc] at a₂
    change _ = _ * (Round.difference _ _ _ - Round.difference _ _ _) at a₃
    refine (eq_of_le_of_rk_le (le_inf (cut_le mono) (cut_mono mono (Finset.subset_insert ..))) ?_).ge
    rw [inf_comm]; linarith [rk_sup_add_inf (cut (C.corner R E) (Insert.insert c s) l.toFinset) (C.corner R E s)]
  obtain ⟨t, i, z⟩ := Finset.exists_subset_card_eq k; obtain ⟨l, d, rfl⟩ := t.exists_list_nodup_eq
  have a := e d (i.trans j)
  rw [𝒜.length_regular.degree _ (by rwa [List.length_map, ← List.toFinset_card_of_nodup d]) (List.forall_mem_map.2 fun i _ => C.nef i) _
    (by rw [← C.width_line, ← 𝒜.width_mul]; exact fun a => ((Real.ample (h.mem _)).pos a).le)] at a
  exact (eq_of_le_of_rk_le (cut_le mono) (by linarith)).ge.trans (Finset.sup_mono i)

end Over
end Colours

theorem cut_piSubspace {T : α → Finset (Fin n) → Ω.Sub Unit} : cut (fun s => directSumSub₄ (T · s)) s t = directSumSub₄ fun i => cut (T i) s t := by
  induction t using Finset.induction with
  | empty => ext; simp [cut, funext_iff]
  | insert c t _ i => simp only [cut_insert, i, piSubspace_sup]

theorem IsCube.isCube_pi {T : α → Finset (Fin n) → Ω.Sub Unit} {D} (h : ∀ i, IsCube (T i) D) : IsCube (fun s => directSumSub₄ (T · s)) D :=
  ⟨fun _ _ l => piSubspace_mono fun i => (h i).mono l, fun a b => by simp only [cut_piSubspace, piSubspace_inf]; exact piSubspace_mono fun i => (h i).injects a b,
    fun a b => cut_piSubspace (T := T) ▸ piSubspace_mono fun i => (h i).onto a b⟩

end SteinbergForms.Cycle.Small
