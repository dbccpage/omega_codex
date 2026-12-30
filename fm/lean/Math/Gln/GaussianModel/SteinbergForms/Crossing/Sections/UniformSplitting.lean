import Gln.GaussianModel.SteinbergForms.Crossing.Sections.SplittingVariants
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.TranslationAction
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Twigs Stage Stage.Sections
open GaussianFoundations.Laurent (Op)

structure Nearly {R ι : Type} [Ring R] [Norm R] [Fintype ι] (ε : ℝ) (a : R) (c : ι → R) (y d : R) (p : ι → R) (h : R) : Prop where
  unit : 1 - ε ≤ ‖d‖
  into (o) : ‖c o * p o‖ ≤ ε
  fixes : ‖y * d - ∑ o, p o - h * a * d‖ ≤ ε

theorem Nearly.map_iff {R R' ι : Type} [Ring R] [Norm R] [Ring R'] [Norm R'] [Fintype ι] {ε a y d h} {c p : ι → R} (f : R →+* R') (e : ∀ x, ‖f x‖ = ‖x‖) :
    Nearly ε (f a) (f <| c ·) (f y) (f d) (f <| p ·) (f h) ↔ Nearly ε a c y d p h := by
  constructor <;> refine fun ⟨x, y, z⟩ => ⟨?_, ?_, ?_⟩ <;> simp_all only [← map_mul, ← map_sum, ← map_sub, implies_true]

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var} {𝒱 : Ultrafilter ℕ}
  {free : (𝒱 : Filter ℕ) ≤ atTop} {T N B : Frame Ω G P} {U V Z Z' : Set Site} {w ε : ℝ} {α : ℕ → Cell G}

variable (v T Z) in
structure Charts where
  gen : Cell G → Gen Ω
  mem : T ∈ v.frames
  countable : Z.Countable
  sub : T.sites ⊆ Z
  sites (ψ) : (gen ψ).sites ⊆ Z
  chart (ψ) : IsChart v.field (gen ψ) T.space (T.K v.pt ψ) ⌊(exc T.space (T.K v.pt ψ))⁻¹⌋₊

variable (v) in
theorem exists_charts {w : Width} (p : w.Pos) (u : U.Countable) : ∃ T Z, T.width = w ∧ Disjoint U Z ∧ Nonempty (Charts v T Z) := by
  obtain ⟨M, m, e, d⟩ := v.toGround.exists_tuple u fun _ : Unit => p
  replace d : Disjoint U (M.frame ()).sites := by have := M.subset_sites (); sites
  obtain ⟨Z, z, -⟩ := exists_spares (W := fun _ : Unit => (M.frame ()).sites) (fun _ => Frame.countable _) Subsingleton.pairwise u fun _ => d
  have h (ψ) : ∃ E : Gen Ω, E.sites ⊆ Z () ∧ IsChart v.field E (M.frame ()).space ((M.frame ()).K v.pt ψ) ⌊(exc (M.frame ()).space ((M.frame ()).K v.pt ψ))⁻¹⌋₊ := by
    obtain ⟨E, c, -⟩ := exists_isChart (Vars.single v).rich_field (v.const_le (v.const_space (m ()))) (v.field_K (m ()) ψ) Set.countable_empty (Frame.countable _) (by simp)
      (Frame.on_space _) (Frame.on_K ..) ((mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.2 (exc_nonneg ..))) (exc_nonneg ..)).trans inv_mul_le_one)
    obtain ⟨g, f, l⟩ := Twigs.exists_perm_into (M.frame ()).countable E.countable (z ()).2.1
    exact ⟨g • E, l.trans (Set.union_subset (z ()).1 le_rfl), by simpa only [On.fixed (Frame.on_space _) f, On.fixed (Frame.on_K ..) f] using! c.smul g⟩
  choose E s c using h
  exact ⟨_, _, e (), (z ()).2.2.2, ⟨E, m (), (z ()).2.2.1, (z ()).1, s, c⟩⟩

variable [S.Smooth]

namespace Charts
variable (C : Charts v T Z)

structure Gives (α : ℕ → Cell G) (t : (stageOf v free).Leaf) : Prop where
  width : t.width = T.width
  frame (i) : (t.twig i).frame = T
  cell (i) : (t.twig i).cell = α i
  ops (i) : (t.ev i).ops = (C.gen (α i)).ops

theorem exists_leaf (f : ∀ i, (stageOf v free).Fine i T.width (α i)) (u : U.Countable) (d : Disjoint U Z) : ∃ t : (stageOf v free).Leaf, C.Gives α t ∧ Disjoint U t.sites := by
  have p (i) := mul_pos T.unit_pos (Cell.area_pos.2 (f i).ne_zero)
  have small : Tendsto (fun i => T.unit * (α i).area) 𝒱 (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun i => (p i).le) (fun i => by
    have := T.unit_pos
    grw [(f i).area, ← mul_assoc, ← Frame.rk_space, rk_le_one, one_mul]) (stageOf v free).tendsto_inv, .of_forall p⟩
  obtain ⟨t, ⟨-, w, e⟩, o⟩ := exists_of_charts (X := stageOf v free) () (T := fun _ => T) (n := fun i => ⌊(T.unit * (α i).area)⁻¹⌋₊) (E := fun i => C.gen (α i)) (fun _ => C.mem) f
    tendsto_const_nhds (fun i => S.exc_K ((f i).fits _ C.mem rfl) v.pt ▸ C.chart (α i))
    (fun i => (mul_le_mul_of_nonneg_right (Nat.floor_le (inv_pos.2 (p i)).le) (p i).le).trans inv_mul_le_one)
    (by simpa only [Function.comp_def, div_inv_eq_mul] using tendsto_nat_floor_div_atTop.comp (tendsto_inv_nhdsGT_zero.comp small))
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint C.countable t.countable u d
  exact ⟨t.move g, ⟨w, fun i => (congrArg (Frame.move · g) (e i).1).trans (T.move_eq_self fun s m => fix s (C.sub m)), fun i => (e i).2,
    fun i => (congrArg (Set.image (g • ·)) (o i).1).trans (congrArg Gen.ops (Gen.smul_eq fun s m => fix s (C.sites (α i) m)))⟩, by simpa using off⟩

variable (free) in
def root : (stageOf v free).Root := { (Vars.single v).root free (sheaf T 0 ⊥).toTuple fun _ => C.mem with
  sites := Z, countable := C.countable, subset _ := Set.iUnion_subset fun _ => C.sub }

theorem picks {Q : ℕ → Cell G → Prop} (h : ∀ i, ∃ᶠ γ in G.thin, Q i γ) (c : V.Countable) (d : Disjoint V Z) :
    Picks (C.root free) fun β q => ∃ t, q = Leaf.star t ∧ C.Gives (β · ()) t ∧ Disjoint V t.sites ∧ ∀ i, Q i (β i ()) := fun {p U} e u o => by
  obtain ⟨β, k, e⟩ := (((stageOf v free).frequently_thin (p := fun i β => Q i (β ()) ∧ (stageOf v free).Fine i T.width (β ())) fun i =>
    (tendsto_pi.2 fun _ => tendsto_id).frequently ((h i).and_eventually ((stageOf v free).eventually_fine i T.width_pos))).and_eventually e).exists
  obtain ⟨t, g, off⟩ := C.exists_leaf (k · |>.2) (u.union c) (o.union_left d)
  rw [Set.disjoint_union_left] at off
  exact ⟨β, e, t.star, ⟨fun _ => rfl, fun _ => g.width, fun _ => g.frame, fun _ => g.cell⟩, t.pad_star ▸ off.1, t, rfl, g, off.2, (k · |>.1)⟩

variable {C} {t s : (stageOf v free).Leaf} {C' : Charts v N Z'} {γ : ℕ → Cell G}

theorem Gives.sec_eq (g : C.Gives α t) (i) : sec v.const (t.ev i) (t.space i) = sec v.const (C.gen (α i)) T.space := by rw [sec, t.space_eq, g.frame, g.ops]; rfl

theorem Gives.sec_mul (g : C.Gives α t) (h : C'.Gives γ s) (d : Disjoint t.sites s.sites) (z : Disjoint Z Z') (i) :
    sec v.const (t.ev i * s.ev i) (t.space i ⊓ s.space i) = sec v.const (C.gen (α i) * C'.gen (γ i)) (T.space ⊓ N.space) := by
  rw [sec, sec, Gen.ops_mul (d.mono (t.subset i) (s.subset i)), Gen.ops_mul (z.mono (C.sites _) (C'.sites _)), t.space_eq, s.space_eq, g.frame, g.ops, h.frame, h.ops]

end Charts

variable (v) in
structure Projections (Y : Sheaf Ω G P Unit) (π : Option (Option Unit) → Op Ω) : Prop where
  field (o) : v.field (π o).graph
  idem (o) : π o * π o = π o
  part (o) : (π (some o)).range = Y.space ⊓ part Y (fun _ => v.pt) Y.cell o
  sum : (π none).range = (π (some none)).range ⊔ (π (some (some ()))).range

variable (v ε) in
def Good (π : Option (Option Unit) → Op Ω) (y : Op Ω) (A B : AddSubgroup (Op Ω)) : Prop :=
  ∃ d ∈ A, ∃ p h, (∀ o, p o ∈ B) ∧ v.field (Op.graph h) ∧ Nearly ε (1 - π none) (1 - π <| some ·) y d p h

variable {l : Filter ℕ} {ψ : Cell G} {rel : ℕ → Ω.Sub Unit} {π : ℕ → Option (Option Unit) → Op Ω} {R : (stageOf v free).Roots}

theorem Late.eventually_good (late : Late v.toGround w l B ψ rel) (𝒜 : R.Forms) (C : Charts v T Z) (C' : Charts v N Z') {n} (root : R n = C'.root free) (u : U.Countable)
    (lies : ∀ i, (sheaf B ψ (rel i)).LiesOn U) (proj : ∀ i, Projections v (sheaf B ψ (rel i)) (π i)) (on : ∀ i o, On U (π i o).graph) (d : Disjoint (U ∪ Z') Z)
    (d' : Disjoint U Z') (wide : ∀ k, w < T.width k) (pos : 0 < ε) : ∀ᶠ i in l, ∀ᶠ α in G.thin, ∀ y ∈ sec v.const (C.gen α) T.space, On (U ∪ Z')ᶜ y.graph →
      ∀ᶠ γ in G.thin, Good v ε (π i) y (sec v.const (C'.gen γ) N.space) (sec v.const (C.gen α * C'.gen γ) (T.space ⊓ N.space)) := by
  by_contra bad
  simp only [not_eventually, not_forall, exists_prop] at bad
  obtain ⟨k, bad, star⟩ := exists_hasStar (X := stageOf v free) (fun _ => sheaf B ψ ⊥) (fun k _ => rel k) ((B.width_pos 0).trans_le (late.within.width () 0).2) u (fun k _ => lies k)
    fun _ _ _ z d i => (late.split (fun _ => v.pt) u lies z d i).mono fun _ h ε p => (bad.and_eventually (h ε p)).exists
  choose α bad fine using fun i => ((bad i).and_eventually ((stageOf v free).eventually_fine i T.width_pos)).exists
  choose y my oy bad using bad
  obtain ⟨t, g, off⟩ := C.exists_leaf fine (u.union C'.countable) d
  rw [Set.disjoint_union_left] at off d
  have oy := on_limOp (𝒰 := 𝒱) (.of_forall oy)
  obtain ⟨p, h⟩ := star.splits u (fun i => lies (k i)) 𝒜 (L := 𝒜.of t.star) (f := limOp 𝒱 y) (fun s => by simpa [𝒜.width_of, Star.width, Leaf.star, g.width] using wide s.2)
    (by rw [𝒜.sites_of, t.pad_star]; exact off.1) (𝒜.forms_le _ (t.pad_star ▸ mem_forms.2 ⟨y, fun i => (g.sec_eq i).ge (my i), rfl⟩)) (On.mono oy (by simp))
  let ρ (o) := limOp 𝒱 fun i => π (k i) o
  have into (o) : (1 - ρ (some o)) * p o = 0 := by
    rw [sub_mul, one_mul, idem_mul (by rw [← map_mul]; exact congrArg _ (funext fun i => (proj _).idem _)) ((h o).2.1.trans_eq _), sub_self]
    simp only [ρ, range_limOp, (proj _).part]; rfl
  have fixes : (limOp 𝒱 y - ∑ o, p o) * ρ none = 0 := by
    have le : (ρ none).range ≤ (limOp 𝒱 y - ∑ o, p o).ker := by simp only [ρ, range_limOp, (proj _).sum, (proj _).part, ultralimit_sup]; exact sup_le (h _).2.2 (h _).2.2
    exact DFunLike.ext _ _ fun z => Op.mem_ker.1 (le (x := fun _ => ρ none z) (by simp))
  obtain ⟨s, fix, same, op⟩ := Twigs.exists_move (x := Option.elim' (limOp 𝒱 y) ρ) C'.countable t.countable off.2
    (Option.rec (On.mono oy (by simp)) fun o => On.compl (on_limOp (.of_forall fun i => on _ o)) d'.symm) p
  have sy : s • limOp 𝒱 y = _ := same none
  have sρ (o) : s • ρ o = ρ o := same (some o)
  choose V sub count oV using op
  obtain ⟨β, -, ⟨e, rfl, ge, de, bad⟩, c, mc, unit, mp⟩ := exists_fraction 𝒜 t.star (n := n) (s := (s • p ·)) (root ▸ C'.picks bad t.countable off.2.symm)
    (fun o => by simpa only [smul_one, 𝒜.smul_eq (L := 𝒜.of t.star) (by rwa [𝒜.sites_of, t.pad_star])] using 𝒜.smul_mem s (h o).1) (Set.countable_iUnion count)
    (fun o => ⟨V o, Set.subset_iUnion .., count o, oV o⟩)
    (by rw [root, t.pad_star]; exact (Set.disjoint_iUnion_right.2 fun o => Set.subset_compl_iff_disjoint_left.1 (sub o)).union_right off.2)
  rw [e.pad_star] at mc
  rw [e.pad_star, t.pad_star] at mp
  obtain ⟨c, mem, rfl⟩ := mem_forms.1 mc
  choose q mq eq using fun o => mem_forms.1 (mp o)
  obtain ⟨r, er, mr⟩ := exists_limOp (x := limOp 𝒱 y - ∑ o, s • p o) (fun _ => (Vars.single v).rich_field)
    ((ops _).sub_mem (Pad.field_of_mem (P := t.toPad) (mem_forms.2 ⟨y, fun i => (g.sec_eq i).ge (my i), rfl⟩)) (op_sum fun o => 𝒜.field (𝒜.smul_mem s (h o).1)))
    Set.countable_empty (by simp)
  have null {x : ℕ → Op Ω} (h : limOp 𝒱 x = 0) : ∀ᶠ i in 𝒱, ‖x i‖ ≤ ε := (tendsto_norm_limOp x).eventually_le_const (by simpa [h, ← Op.rk_range])
  have a (o) := null (x := (1 - fun i => π (k i) (some o)) * q o) (by
    rw [map_mul, map_sub, _root_.map_one, eq, ← mul_assoc]
    exact mul_eq_zero_of_left (by simpa only [smul_mul', smul_sub, smul_one, smul_zero, sρ] using congr(s • $(into o))) _)
  have b := null (x := y * c - ∑ o, q o - r * (1 - fun i => π (k i) none) * c) (by
    have := congr(s • $fixes)
    simp only [smul_mul', smul_sub, Finset.smul_sum, smul_zero, sρ, sy, Option.elim'] at this
    simp only [map_mul, map_sub, _root_.map_one, map_sum, eq, er, ← Finset.sum_mul]
    generalize ∑ o, s • p o = x at this
    linear_combination (norm := (simp only [ρ]; noncomm_ring)) this * limOp 𝒱 c)
  obtain ⟨i, a, b, unit⟩ := ((eventually_all.2 a).and (b.and ((tendsto_norm_limOp c).eventually_const_le (u := 1 - ε) (by linarith)))).exists
  exact bad i ⟨c i, (ge.sec_eq i).le (mem i), (q · i), r i, fun o => (g.sec_mul ge de d.2.symm i).le (mq o i), (mr i).1, unit, a, by simpa using b⟩

end SteinbergForms.Sections
