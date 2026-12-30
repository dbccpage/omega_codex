import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.PathSections
import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.SplitFactor

noncomputable section
namespace SteinbergForms.Cycle.Small
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
open GaussianFoundations.Laurent (Op)
open SteinbergForms.Twigs (mat mat_mul mat_apply op_mul op_sum op_one op_zero op_sub op_add op_neg)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι α β : Type} [MulAction G P] [Fintype ι] [Fintype α] [Fintype β]
  {S : Variety Ω G P} {F : S.Ground} {𝒜 : FormsOn K ι F} {A U V : Set Site} {E E' : 𝒜.Line}
set_option linter.unusedSectionVars false
variable [Fact 𝒜.Tied] [IsRich Ω] {v w t : ℝ} {a k : ℕ} {Y : Complex Ω G P ι Unit} {X : Pre 𝒜 Unit} {e : ℕ → Ω.Map Unit Unit} {p : List (Stop Ω G P ι)}
  {M T : Stop Ω G P ι}
open Matrix (diagonal)

structure Images (Y : Term Ω G P ι Unit) (e : Ω.Map Unit Unit) (q : Op K) (E : 𝒜.Line) (V : Set Site) (w : ℝ) : Prop where
  valid : Y.Valid F V
  proj : Projects e Y.top F V
  cuts : Cuts q E V
  ker : q.ker = 𝒜.emb e.ker ⊔ Finset.univ.sup (atoms 𝒜 Y)
  presents : Presents 𝒜 q.ker (fun M => e.ker ⊓ M.space ⊔ nulls Y M) V w

theorem SplitsPaths.exists_images (h : SplitsPaths 𝒜 v k w) {Y : ℕ → Term Ω G P ι Unit} (o : ∀ a, (Y a).OnPath F V p) (q : IsPath F v ∅ p) (n : p.length ≤ k)
    (y : ∀ a, (Y a).Valid F U) (u : U.Countable) (pw : 0 ≤ w) (c : A.Countable) (d : Disjoint U A) :
    ∃ (e q : ℕ → _) (E : 𝒜.Line), ∃ V ⊇ U, Disjoint V A ∧ ∀ a, Images (Y a) (e a) (q a) E V w := by
  choose e ce oe mem fix using fun a => exists_proj (y a).const_top c (On.mono (y a).on_top d.subset_compl_right)
  obtain ⟨W, s, v, z⟩ := On.exists_countable_family oe
  have y' (a) := (y a).mono (Set.subset_union_left (t := W))
  have k (a) := (h.splits (o a) q n (y' a) (u.union v)).presents (y' a) ((o a).isSlim q) ⟨ce a, On.inr (z a), mem a, fix a⟩
  obtain ⟨q, E, V, l, d, i⟩ := exists_cuts (k · |>.splits) pw c (by sites)
  exact ⟨e, q, E, V, by sites, d, fun a => ⟨(y' a).mono l, ⟨ce a, On.mono (On.inr (z a)) l, mem a, fix a⟩, (i a).1, (i a).2, (i a).2 ▸ (k a).mono (i a).1.countable l⟩⟩

theorem Images.le_mul {J j r} (h : Images J j r E V w) [DecidableEq α] {X : Pre 𝒜 α} {x η} (y : X.Valid U) (s : X.Split U w) (d : Disjoint U V) (pw : 0 < w) (pη : 0 ≤ η)
    (pos : ∀ i s, (dim G ι + 1) * (w + w) < 𝒜.width (X.line i) s + x s) (b : ∀ k ≤ dim G ι + 1, ∀ j ∈ Set.Icc a (a + dim G ι), X.HomologyLe j (x + k • fun _ => w + w) η) :
    (X.mul r E).HomologyLe a x ((dim G ι + 1) * 2 ^ (dim G ι + 1) * (rk J.top * η)) := by
  have c : F.const.HasMap j := h.proj.const
  have fix {x} := up_eq_self (𝒜 := 𝒜) (x := x) c h.valid.const_top h.proj.fix; have mem := up_apply_top (𝒜 := 𝒜) c h.valid.const_top h.proj.mem
  have e : (up 𝒜 j).range = 𝒜.emb J.top := le_antisymm (fun v m => have ⟨x, e⟩ := Op.mem_range.1 m; by convert mem x; exact e.symm) fun v m => Op.mem_range.2 ⟨_, fix m⟩
  rw [← 𝒜.emb.rk_eq h.valid.const_top, ← e, Op.rk_range]
  refine y.le_mul s h.cuts h.presents.splits ⟨h.cuts.countable, 𝒜.isLine_one, le_of_eq (by simpa [eq_comm] using 𝒜.width_mul 1 1), by simp [𝒜.sites_one],
    up_mem c 𝒜.isLine_one (𝒜.sites_one ▸ on_all _), on_up c h.proj.on⟩ (DFunLike.ext _ _ fun x => fix (mem x)) (by rw [𝒜.const_eq, graph_up c]; exact ⟨_, c, rfl⟩)
    (fun v m => h.ker.ge (inl ?_)) d pw.le pw pη pos b
  have z := Op.mem_ker.1 m; rw [up, toOp_apply] at z
  convert up_apply_top (𝒜 := 𝒜) (Class.HasMap.sub .one c) (c.preimage F.const.bot) h.proj.sub_mem (v ()); simp [up, toOp_apply, c, Class.HasMap.one, z]

structure Presented (Y : Complex Ω G P ι Unit) (X : Pre 𝒜 Unit) (e : ℕ → Ω.Map Unit Unit) (U : Set Site) (w : ℝ) : Prop where
  complex : Y.Valid F U
  valid : X.Valid U
  split : X.Split U w
  d : ∀ a, X.d (a + 2) = diagonal fun _ => up 𝒜 ((Y.d a).comp (e (a + 1)))
  images : ∃ E : 𝒜.Line, ∃ V ⊆ U \ 𝒜.sites (X.line ()), Y.Valid F V ∧ ∀ a, Images (Y.term a) (e a) (X.q (a + 1) ()) E V w

theorem SplitsPaths.exists_presented (h : SplitsPaths 𝒜 v k w) (o : ∀ a, (Y.term a).OnPath F U p) (q : IsPath F v ∅ p) (n : p.length ≤ k) (y : Y.Valid F U) (u : U.Countable)
    (pw : 0 ≤ w) (c : A.Countable) (d : Disjoint U A) (x) : ∃ (X : Pre 𝒜 Unit) (e : _), ∃ V ⊇ U, Disjoint V A ∧ 𝒜.width (X.line ()) = x ∧ Presented Y X e V w := by
  obtain ⟨e, q, E, V, s, d, i⟩ := h.exists_images o q n y.term u pw c d
  have k := (i 0).cuts; have := k.sites; replace y := y.mono s
  obtain ⟨L, l, wL, off⟩ := 𝒜.exists_apart x (k.countable.union c); have cV := k.countable.union (𝒜.countable L)
  have ce (a) : F.const.HasMap (e a) := (i a).proj.const
  have cd (a) := Class.HasMap.comp (y.const a) (ce (a + 1))
  have atom {a j x} (m : (fun _ => x) ∈ atoms 𝒜 (Y.term a) j) : q a x = 0 := Op.mem_ker.1 ((i a).ker.ge (inr (Finset.le_sup (f := atoms 𝒜 _) (Finset.mem_univ j) m)))
  refine ⟨⟨fun _ => L, fun _ => E * L, fun | 0, _ => 0 | a + 1, _ => q a, fun | 0 | 1 => 0 | a + 2 => diagonal fun _ => up 𝒜 ((Y.d a).comp (e (a + 1)))⟩, e, V ∪ 𝒜.sites L,
    by sites, by sites, wL, y.mono Set.subset_union_left, ⟨cV, fun _ => ⟨l, by simp⟩, fun _ => ⟨𝒜.isLine_mul.2 ⟨k.isLine, l, by sites⟩, by rw [𝒜.sites_mul]; sites⟩,
      fun _ => by simpa [𝒜.width_mul] using k.nef, ?_, ?_, rfl, ?_, ?_⟩, ?_, fun _ => rfl, E, V, by dsimp only; sites, y, i⟩
  · rintro (_ | a) _; exact ⟨zero_mem _, op_zero⟩
    exact ⟨by simpa using twist_mem (i a).cuts.mem l (by rw [𝒜.sites_one]; sites) (by sites [(i a).cuts.on]), On.inl (i a).cuts.on⟩
  · rintro (_ | _ | a) _ _; exact ⟨zero_mem _, op_zero⟩; exact ⟨zero_mem _, op_zero⟩
    have o : On V ((Y.d a).comp (e (a + 1))).graph := Class.HasMap.comp (On.mono (y.on_d a) Set.sdiff_subset) (i _).proj.on
    exact ⟨up_mem (cd a) l (by sites), on_up (cd a) (On.inl o)⟩
  · rintro (_ | _ | a) x m; simp; simp
    rw [mem_ker, mat_diagonal] at m; change x ∈ (mat (diagonal _ * diagonal _)).ker; rw [Matrix.diagonal_mul_diagonal, mem_ker, mat_diagonal]
    refine funext fun _ => Op.mem_ker.1 (sup_le (c := (q a * up 𝒜 ((Y.d a).comp (e (a + 1)))).ker) ?_ (Finset.sup_le fun j _ => ?_)
      ((i (a + 1)).ker.le (x := x) (Op.mem_ker.2 (congrFun m ())))) <;> intro v m <;> rw [Op.mem_ker, Op.mul_apply, up_comp (y.const a) (ce _)]
    · rw [show up 𝒜 (e (a + 1)) (v ()) = 0 by
        simpa [funext_iff] using up_apply (x := v ()) (ce _) ((ce (a + 1)).preimage F.const.bot) F.const.bot (image_le_iff.2 le_rfl) m, map_zero, map_zero]
    · rw [up_eq_self (x := v ()) (ce _) (y.term _).const_top (i _).proj.fix (atoms_le (y.term _) j m)]
      exact atom (up_atoms (y.term (a + 1)) (y.term a) rfl (y.const a) (On.mono (y.on_d a) fun _ => And.right) (y.top a) (y.rel a) j _ m)
  · rintro (_ | _ | _ | a); simp; simp; simp
    change diagonal (fun _ => q a) * (diagonal _ * diagonal _) = 0
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_zero]; refine funext fun _ => DFunLike.ext _ _ fun x => atom (j := none) ?_
    exact (up_comp (cd a) (cd (a + 1)) x).subst (motive := fun z => (fun _ => z) ∈ atoms 𝒜 _ none)
      (up_apply_top ((cd a).comp (cd _)) (y.term a).const.2 (fun x => apply_mem (y.square a) (apply_mem le_rfl ((i (a + 2)).proj.mem x)) |> fun h => by
        rwa [Lin.Map.comp_apply, Lin.Map.comp_apply, Lin.Map.comp_apply, (i (a + 1)).proj.fix _ (apply_mem (y.top _) ((i (a + 2)).proj.mem x))]) x)
  · rintro (_ | a) _; exact splits_ite (cV.mono Set.sdiff_subset) False
    exact (i a).presents.splits.mono (cV.mono Set.sdiff_subset) (by dsimp only; sites) le_rfl

theorem mem_null {R : Real 𝒜} {x} : x ∈ X.null R E a ↔ x ∈ (R.op (X.line () * E) (X.line' () * E) (X.q a ())).ker := by
  rw [mem_ker, Real.map_diagonal, Op.mem_ker, funext_iff, Unique.forall_iff]; rfl

theorem hom_le_homology {N : Tuple Ω G P ι} {B C : Ω.Sub Unit} {d : ℕ → Ω.Map Unit Unit} {X : ℕ → Ω.Sub Unit} (y : Y.Valid F U) (h : ∀ a, Projects (e a) (Y.top a) F U)
    (on : On (U ∪ N.sites)ᶜ C) (g : B = C ⊓ N.space) (o : On Uᶜ B) (into : ∀ a x, d a x ∈ B) (k₀ : ∀ {x}, x ∈ B → (x ∈ X (a + 1) ↔ e a x ∈ (Y.term a).null N id 1))
    (k₁ : ∀ {x}, x ∈ B → (x ∈ X (a + 2) ↔ e (a + 1) x ∈ (Y.term (a + 1)).null N id 1)) (d₀ : ∀ x ∈ B, d (a + 2) x = Y.d a (e (a + 1) x))
    (d₁ : ∀ x ∈ B, d (a + 2 + 1) x = Y.d (a + 1) (e (a + 2) x)) : hom d B X (a + 2) ≤ rk C * (Y.hang ⟨N, 0⟩).homology (a + 1) := by
  have od (a) : (On (U ∪ N.sites)).HasMap (Y.d a) := On.inl (On.mono (y.on_d a) Set.sdiff_subset)
  have ot (a) : On (U ∪ N.sites) (Y.top a ⊓ N.space) := Class.inf _ (On.inl (y.term a).on_top) (On.inr N.on_space)
  have or (a) := (y.term a).on_null N id 1
  change _ ≤ _ * exc (Y.top (a + 1) ⊓ N.space.pow _ ⊓ (Y.d a).preimage ((Y.term a).null N id 1)) ((Y.term (a + 1)).null N id 1 ⊔ (Y.d (a + 1)).image (Y.top (a + 2) ⊓ N.space.pow _))
  rw [pow_unit, mul_comm, ← Cycle.excess_inf_eq_mul_rank (Class.inf _ (ot _) ((od a).preimage (or a))) (Class.sup _ (or _) ((od _).image (ot _))) on, hom]
  refine (quotRank_le_add_of_exact (Z' := ⊥) (B' := ⊥) (0 : Ω.Map Unit Unit) (e (a + 1)) (by simp) (fun x m => ?_) fun x m b => ⟨0, zero_mem _, ?_⟩).trans_eq (add_eq_right.2 (excess_self₃ _)) <;>
    rw [Lin.Sub.mem_inf, mem_preimage] at m <;> have p := Lin.Sub.mem_inf.1 (g.le ((h (a + 1)).keeps o m.1))
  · have q := (k₀ (into (a + 2) x)).1 m.2; rw [d₀ x m.1, (h a).fix _ (apply_mem (y.top a) ((h _).mem x))] at q
    exact ⟨⟨⟨(h _).mem x, p.2⟩, mem_preimage.2 q⟩, p.1⟩
  have q := Lin.Sub.mem_inf.2 ⟨b, p.1⟩
  rw [Indep.sup_inf (On.indep_compl (or _) on) (On.indep_compl ((od _).image (ot _)) on), ← image_inf (On.indep_compl (od _) on) (On.indep_compl (ot _) on)] at q
  obtain ⟨u, t, q⟩ := mem_sup_image.1 q; simp only [Lin.Sub.mem_inf] at t q; have k := g.ge (Lin.Sub.mem_inf.2 ⟨t.2, t.1.2⟩)
  refine mem_sup_image.2 ⟨u, k, ?_⟩
  rw [map_zero, sub_zero, k₁ (sub_mem m.1 (into _ u)), d₁ u k, (h (a + 2)).fix u t.1.1, map_sub, (h (a + 1)).fix _ (apply_mem (y.top (a + 1)) t.1.1)]; exact q.1

namespace Presented
variable (h : Presented Y X e U w)
include h

theorem mono (c : V.Countable) (l : U ⊆ V) : Presented Y X e V w := ⟨h.complex.mono l, h.valid.mono c l, h.split.mono c l, h.d,
  h.images.imp fun _ => .imp fun _ => And.imp_left (Set.sdiff_subset_sdiff_left l).trans'⟩

theorem proj (a) : Projects (e a) (Y.top a) F U := have ⟨_, _, s, _, i⟩ := h.images; { (i a).proj with on := On.mono (i a).proj.on (s.trans Set.sdiff_subset) }

variable (c : A.Countable) (l : 𝒜.IsLine E) (d : Disjoint U (𝒜.sites E)) (o : Disjoint A (U ∪ 𝒜.sites E)) (one : 1 ≤ 𝒜.width (X.line () * E))
include l d o one

theorem ample (s : V ⊆ U \ 𝒜.sites (X.line ())) : Ample (A ∪ V) (X.line () * E) :=
  ⟨𝒜.isLine_mul.2 ⟨(h.valid.line _).1, l, d.mono_left (h.valid.line _).2⟩, fun s => one_pos.trans_le (one s), by rw [𝒜.sites_mul]; sites [(h.valid.line ()).2]⟩

theorem large_diff (a) : ∀ᶠ R in large 𝒜 A, ∀ x ∈ R.Γ (X.line () * E), X.diff R E (a + 2) x = Y.d a (e (a + 1) x) := by
  obtain ⟨_, V, s, y, i⟩ := h.images; have k := h.ample l d o one s
  refine (large_up (k.anti Set.subset_union_left) (Class.HasMap.comp (y.const a) (i (a + 1)).proj.const)
    (On.mono (Class.HasMap.comp (On.mono (y.on_d a) Set.sdiff_subset) (i _).proj.on) (by sites [k.off]))).mono fun R u x m => ?_
  rw [Pre.diff, h.d, Real.map_diagonal]; exact funext fun _ => u.2 x m

omit l d o one in
theorem le_gap {N : Tuple Ω G P ι} {x} (d : Disjoint N.sites U) (n : ∀ i, N.frame i ∈ F.frames ∧ ∀ s, (N.frame i).width s = 𝒜.width (X.line ()) (i, s) + x (i, s))
    (pw : 0 ≤ w) (b : ∀ s, (dim G ι + 1) * w + 1 ≤ 𝒜.width (X.line ()) s + x s) : X.HomologyLe (a + 2) x (Y.gap N (a + 1)) := by
  obtain ⟨E, l, rfl, o⟩ := 𝒜.exists_apart x (h.valid.countable.union N.countable); rw [Set.disjoint_union_left] at o
  have off := d.union_right o.2; have wd := 𝒜.width_mul (X.line ()) E
  have one : 1 ≤ 𝒜.width (X.line () * E) := wd ▸ fun s => le_of_add_le_of_nonneg_right (b s) (by positivity)
  obtain ⟨_, V, s, -, i⟩ := h.images; have y := h.complex
  have dict (a) := (i a).presents.ker_eq (i a).cuts pw N.countable (by sites) (h.ample l o.1 off one s) one (wd ▸ fun s => (lt_add_one _).trans_le (b s))
  obtain ⟨R, ⟨z, k₀, k₁, d₀, d₁⟩, root⟩ := exists_real ((h.valid.within l o.1 off fun _ s => one_pos.trans_le ((wd ▸ one) s)).and ((dict a).and ((dict (a + 1)).and
    ((h.large_diff l o.1 off one a).and (h.large_diff l o.1 off one (a + 1)))))) (X.line () * E) N (by rintro _ ⟨⟩; exact ⟨le_rfl, wd ▸ n⟩)
  obtain ⟨C, -, on, r, g⟩ := Real.exists_coeff (z.mem ()); rw [root N rfl] at k₀ k₁ on r g
  replace on : On (U ∪ N.sites)ᶜ C := by sites [z.sub]
  have oΓ : On Uᶜ (R.Γ (X.line () * E)) := by rw [g]; sites [N.on_space]
  have iff {a} (k : ∀ E', R.Form (X.line () * E) E' (X.q (a + 1) ()) → R.Γ (X.line () * E) ⊓ (R.op (X.line () * E) E' (X.q (a + 1) ())).ker =
      R.Γ (X.line () * E) ⊓ ((e a).ker ⊓ N.space ⊔ nulls (Y.term a) N)) {x} (m : x ∈ R.Γ (X.line () * E)) : x ∈ X.null R E (a + 1) ↔ e a x ∈ (Y.term a).null N id 1 := by
    have := SetLike.ext_iff.1 (k _ ((z.q (a + 1)).2.2 () ())) x
    rw [Lin.Sub.mem_inf, Lin.Sub.mem_inf, and_iff_right m, and_iff_right m, nulls_eq (y.term a) d.symm] at this; rw [mem_null, this, mem_sup_iff]
    refine ⟨fun ⟨u, p, q⟩ => ?_, fun p => ⟨_, p, (h.proj a).sub_mem x, (g.le (sub_mem m ((h.proj a).keeps oΓ m))).2⟩⟩
    rwa [sub_eq_zero.1 ((map_sub ..).symm.trans (mem_ker.1 q.1)), (h.proj a).fix u (Term.null_le (y.term a).rel_le p).1]
  have space : R.space (X.line · * E) = R.Γ (X.line () * E) := Real.space_unit (L := X.line () * E)
  have into (a x) : X.diff R E a x ∈ R.Γ (X.line () * E) := space.le ((z.d a).mem x)
  refine (h.valid.le l o.1).mono (le_of_mul_le_mul_left ?_ R.sec.scale_pos)
  rw [← z.hom_eq, ← r, Complex.gap, mul_assoc, mul_div_cancel₀ _ N.unit_pos.ne', space]
  exact hom_le_homology (a := a) (N := N) (d := X.diff R E) (X := X.null R E) y h.proj on g oΓ into (iff (a := a) k₀) (iff (a := a + 1) k₁) d₀ d₁

theorem large_reads {J j r} (k : Images J j r E' V w) (c : A.Countable) (i : Disjoint V (A ∪ (U ∪ 𝒜.sites E))) (pw : 0 < w)
    (b : ∀ s, (dim G ι + 1) * (w + w) < 𝒜.width (X.line () * E) s) (a) : ∀ᶠ R in large 𝒜 A, (X.mul r E').Within R (U ∪ V) E → ∀ Q, On (U ∪ V)ᶜ Q →
      letI M := R.M (X.line () * E); letI B := R.Γ (X.line () * E) ⊓ Q
      Reads B ((X.mul r E').null R E (a + 1)) (B ⊓ Y.top a ⊓ J.top) ((Y.term a).null M id 1 ⊓ J.top ⊔ Y.top a ⊓ J.null M id 1) ∧
        ∀ x ∈ B, x - e a x ∈ (X.mul r E').null R E (a + 1) := by
  obtain ⟨L, W, s, -, m⟩ := h.images; replace m := m a
  have apart : Disjoint W V := by sites
  have p := m.presents.mul apart pw.le pw k.presents; rw [← ker_mul m.cuts.on (On.mono k.cuts.on apart.subset_compl_left)] at p
  have am := h.ample l d o one s; have := m.cuts.sites; have := k.cuts.sites
  refine (p.ker_eq (E' := L * E') ⟨m.cuts.countable.union k.cuts.countable, 𝒜.isLine_mul.2 ⟨m.cuts.isLine, k.cuts.isLine, by sites⟩,
    𝒜.width_mul .. ▸ add_nonneg m.cuts.nef k.cuts.nef, by rw [𝒜.sites_mul]; sites,
    𝒜.comp_mem (by simpa using twist_mem m.cuts.mem k.cuts.isLine (by rw [𝒜.sites_one]; sites) (by sites [m.cuts.on])) k.cuts.mem, op_mul (On.inl m.cuts.on) (On.inr k.cuts.on)⟩
    (by positivity) c (by sites) { am with off := by rw [𝒜.sites_mul]; sites [(h.valid.line ()).2] } one b).mono fun R eq z Q q => ?_
  obtain ⟨C, -, on, -, g⟩ := Real.exists_coeff (L := X.line () * E) (z.mem ()); have off := Real.off (L := X.line () * E) (z.mem ()); have := z.sub; have y := h.complex.term a
  replace eq := eq _ ((z.q (a + 1)).2.2 () ()); beta_reduce at eq; rw [nulls_eq y (by sites), nulls_eq k.valid (by sites)] at eq
  exact reads (h.proj a) k.proj (by rw [g]; sites [(R.M (X.line () * E)).on_space]) (inf_le_of_left_le (g.trans_le inf_le_right))
    ⟨On.mono y.on_top (by sites), by sites [y.on_null (R.M (X.line () * E)) id 1], (Term.null_le y.rel_le).trans inf_le_left⟩
    ⟨by sites [k.valid.on_top], by sites [k.valid.on_null (R.M (X.line () * E)) id 1], (Term.null_le k.valid.rel_le).trans inf_le_left⟩ (by sites)
    fun x m => mem_null.trans ((and_congr_right_iff.1 (SetLike.ext_iff.1 eq x)) m.1)

end Presented

theorem Images.large_reads {J j r L} (k : Images J j r E' V w) (c : A.Countable) (i : Disjoint A V) (pw : 0 ≤ w) (a : Ample (A ∪ V) L) (one : 1 ≤ 𝒜.width L)
    (b : ∀ s, (dim G ι + 1) * w < 𝒜.width L s) : ∀ᶠ R in large 𝒜 A, ∀ E, R.Form L E r → ∀ Q, On Vᶜ Q →
      Reads (R.Γ L ⊓ Q) (R.op L E r).ker (R.Γ L ⊓ Q ⊓ J.top) (J.null (R.M L) id 1) := by
  filter_upwards [k.presents.ker_eq k.cuts pw c i a one b, large_subset k.cuts.countable i] with R eq s E f Q q
  obtain ⟨C, -, on, -, g⟩ := Real.exists_coeff f.1; have off := Real.off f.1
  replace eq := eq E f; rw [nulls_eq k.valid (by sites)] at eq
  simpa using (reads (U := ∅) (e := 1) (Z := ⊤) (N := ⊥) (B := R.Γ L ⊓ Q) (X := (R.op L E r).ker) ⟨Class.HasMap.one, Class.HasMap.one, by simp, by simp⟩ k.proj
    (by rw [g]; sites [(R.M L).on_space]) (inf_le_of_left_le (g.trans_le inf_le_right)) ⟨Class.top _, Class.bot _, le_top⟩
    ⟨on_all _, on_all (J.null (R.M L) id 1), (Term.null_le k.valid.rel_le).trans inf_le_left⟩ (by simp)
    fun x m => by rw [Lin.Map.ker, Lin.Map.preimage_one, bot_inf_eq, sup_bot_eq, bot_sup_eq]; exact (and_congr_right_iff.1 (SetLike.ext_iff.1 eq x)) m.1).1

end SteinbergForms.Cycle.Small
