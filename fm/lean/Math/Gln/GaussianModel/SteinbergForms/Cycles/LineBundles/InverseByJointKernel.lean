import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.GenericSectionLengths

noncomputable section
namespace SteinbergForms.Twigs.Stage
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {G : DimGroup} {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {X : Stage G ι} {R : X.Root} {j : ι}
  {ε V c : ℝ} {v : ℕ} {B B' : X.Seq Unit} {P Q : X.Pad}

set_option linter.unusedSectionVars false

abbrev Root.frame (R : X.Root) (j i) := (R.tuple i).frame j

namespace Star
variable (t : X.Star α) (ν : X.Star β)

def sum (d : Disjoint t.pad.sites ν.pad.sites) : X.Star (α ⊕ β) := ⟨Sum.elim t.leaf ν.leaf, by
  rintro (a | a) (b | b) n
  exacts [t.disjoint (by simpa using n), d.mono (t.subset a) (ν.subset b), d.symm.mono (ν.subset a) (t.subset b), ν.disjoint (by simpa using n)]⟩

def total : Width := ∑ a, (t.leaf a).width

def Over (j : ι) : Prop := ∀ a, (t.leaf a).factor = j

def tied (R : X.Root) (j : ι) : X.Seq Unit := fun i => FrameWithGenericSections.frameDiagonalSum (R.frame j i) (t.starSequenceFrame i) univ

def core : X.Seq Unit := fun i => univ.inf (ν.starSequenceFrame i · |>.gen 2)

def kern (R : X.Root) (j : ι) : X.Seq Unit := fun i =>
  (R.frame j i).space ⊓ t.pad.space i ⊓ (ν.core i ⊓ univ.inf fun a => (ν.leaf a).star.tied R j i ⊔ t.tied R j i)

theorem pad_sum (d) : (t.sum ν d).pad = t.pad.mul ν.pad d := by
  simp only [pad, Pad.prod, Pad.mul, ← univ_disjSum_univ, prod_disjSum, inf_disjSum, sup_disjSum]; rfl

theorem sites_sum (d) : (t.sum ν d).pad.sites = t.pad.sites ∪ ν.pad.sites := by rw [pad_sum, Pad.sites_mul]

@[simp] theorem total_sum (d) : (t.sum ν d).total = t.total + ν.total := Fintype.sum_sum_type _

@[simp] theorem total_star (t : X.Leaf) : t.star.total = t.width := by simp [total]

theorem tied_sum (d i) : (t.sum ν d).tied R j i = t.tied R j i ⊔ ν.tied R j i := sup_disjSum ..

variable {t ν} in
theorem Over.sum (h : t.Over j) (k : ν.Over j) (d) : (t.sum ν d).Over j := Sum.rec h k

theorem tendsto_total : Tendsto (fun i => ∑ a, (t.starSequenceFrame i a).frame.width) X.𝒰 (𝓝 t.total) := tendsto_finsetSum _ fun _ _ => Leaf.tendsto_width _

theorem space_eq (i) : t.pad.space i = Stars.spaces (t.starSequenceFrame i · |>.frame) := by simp only [Pad.prod_space, Leaf.space_eq]; rfl

theorem const_core (i) : (X.vars i).const (ν.core i) := Class.finsetInf _ fun _ _ => Leaf.const_gen ..

theorem on_core (i) : On ν.pad.sites (ν.core i) := Class.finsetInf _ fun a _ => On.mono (Leaf.on_gen ..) (ν.subset a)

theorem on_tied (i) : On ((R.frame j i).sites ∪ t.pad.sites) (t.tied R j i) :=
  Class.finsetSup _ fun a _ => On.mono (Frame.on_D ..) (Set.union_subset_union_right _ ((Leaf.frame_subset ..).trans (t.subset a)))

theorem on_kern (i) : On ((R.frame j i).sites ∪ (ν.pad.sites ∪ t.pad.sites)) (t.kern ν R j i) :=
  Class.inf _ (Class.inf _ (On.inl (Frame.on_space _)) (On.inr (On.inr (t.pad.on_space i)))) (Class.inf _ (On.inr (On.inl (ν.on_core i)))
    (Class.finsetInf _ fun a _ => Class.sup _ (On.mono (on_tied ..) (by grw [Leaf.pad_star, ν.subset, ← Set.subset_union_left (s := ν.pad.sites)]))
      (On.mono (t.on_tied i) (Set.union_subset_union_right _ Set.subset_union_right))))

theorem mul_rk_le (s : Finset β) : ∀ᶠ i in X.𝒰, (Pad.prod _ ν.disjoint s).n i * rk (s.inf (ν.starSequenceFrame i · |>.gen 2)) ≤ 2 ^ #s :=
  (ν.rk_gens 2 s).mono fun i e => by grw [e, mul_left_comm, ν.le_one]; simp

namespace Over
variable {t} (h : t.Over j)
include h

theorem ker_eq (i) : t.pad.ker i = Stars.kernels (t.starSequenceFrame i · |>.frame) (t.starSequenceFrame i · |>.cell) ((X.vars i).var j).pt := by
  simp only [Pad.prod_ker, Leaf.ker_eq, h _]; rfl

theorem relations_eq_singleFactor : t.starSequenceRelations R = t.tied R j := by ext1; simp only [starSequenceRelations, h _]; rfl

theorem width_eq : t.width = Pi.single j t.total := by simp only [width, h _]; exact (map_sum (AddMonoidHom.single (fun _ => Width) j) ..).symm

theorem thin_tied (d : Disjoint R.sites t.pad.sites) (i) (p : 0 < ε) : ∀ᶠ ψ : Cell G in G.thin,
    exc ((R.frame j i).space ⊓ t.tied R j i) (t.pad.ker i ⊔ (R.frame j i).K ((X.vars i).var j).pt ψ) ≤ ε * ((R.frame j i).unit * ψ.area) := by
  let T : Tuple (X.E i) G (X.Z i) Unit := ⟨fun _ => R.frame j i, Subsingleton.pairwise⟩
  obtain ⟨A, o, n, k⟩ := (Vars.single ((X.vars i).var j)).thin_knots T (fun a => (Leaf.frame_subset _ i).trans (t.subset a)) (t.starSequenceFrame i · |>.cell) default p
  filter_upwards [(tendsto_pi.2 fun _ => tendsto_id).eventually k] with ψ k
  replace d := d.mono_left ((Tuple.subset_sites _ j).trans (R.subset i))
  have e := excess_sup_pow_le_add_mul (On.compl o d) (On.compl (t.pad.on_ker i) d) (Frame.on_space _) (Frame.on_K _ ((X.vars i).var j).pt ψ)
    (Y := (R.frame j i).space ⊓ t.tied R j i) (by simp)
  rw [pow_unit, (excess_eq_zero₂ (a := _ ⊓ t.tied R j i) (b := A ⊔ _)).2 (inf_le_of_right_le (k.trans (by simp [Vars.K, Vars.kernels, Vars.single, T]))), zero_add] at e
  exact e.trans (mul_le_mul (h.ker_eq i ▸ n) (Frame.excess_space_le₂ ..) (exc_nonneg ..) p.le)

theorem thin_le (d : Disjoint R.sites t.pad.sites) (l : G.vol (R.width j + t.total) < V) (p : 0 < ε) : ∀ᶠ i in X.𝒰, ∀ᶠ ψ : Cell G in G.thin, ∀ N Y,
    (X.vars i).const N → (X.vars i).const Y → On (R.sites ∪ t.pad.sites)ᶜ N → Y ≤ (R.frame j i).space ⊓ t.pad.space i ⊓ N →
      t.pad.n i * exc Y (t.tied R j i) / (R.frame j i).unit ≤
        V * (t.pad.n i * exc Y (t.pad.ker i ⊔ (R.frame j i).K ((X.vars i).var j).pt ψ) / ((R.frame j i).unit * ψ.area) + ε * rk N) := by
  have z : 0 < G.vol (R.width j + t.total) := G.vol_pos ((R.width_pos j).add (sum_nonneg fun _ _ => Leaf.width_nonneg _))
  obtain ⟨W, a, b⟩ := exists_between (lt_min l (lt_add_of_pos_right _ (show 0 < ε / 4 * G.vol (R.width j + t.total) by positivity)))
  rw [lt_min_iff] at b
  have w := t.tendsto_total.const_add (R.width j)
  have k := tendsto_finsetSum univ fun a _ => (t.leaf a).tendsto_peak
  filter_upwards [t.isStar d,
    ((G.continuous_vol.tendsto _).comp (w.add (k.const_mul 2))).eventually_lt_const (u := W) (by simpa),
    ((G.continuous_vol.tendsto _).comp (w.sub k)).eventually_const_lt (u := W - ε / 4 * W) (by rw [sum_const_zero, sub_zero]; nlinarith)] with i s hi lo
  let e := (Equiv.subtypeUnivEquiv h).symm
  filter_upwards [(bounds_star ((X.vars i).var j) (((X.vars i).le j).frames (R.mem i j)) (L := (t.starSequenceFrame i · |>.frame)) (α := (t.starSequenceFrame i · |>.cell))
    ⟨(s j).mem, (s j).wide.trans_eq' (by rw [← e.sum_comp]; rfl), fun a => (s j).fits (e a), fun a => (s j).root (e a), (s j).leaves.comp_of_injective e.injective⟩
    (fun _ => ((X.vars i).le j).frames (Leaf.mem ..)) (fun _ => Leaf.ne_zero _ _) (by rw [R.width_eq]) smul_sum (by positivity) hi lo).2.2, Cell.thin_ne_zero]
    with ψ q n N Y c y o m
  have r := (Tuple.subset_sites _ j).trans (R.subset i)
  rw [← t.space_eq, ← h.ker_eq, sup_comm] at q
  replace q := q.mul (Z := ⊥) ((X.vars i).var j).rich (R.countable.union t.pad.countable) (Class.inf _ (On.inl (On.mono (Frame.on_space _) r)) (On.inr (t.pad.on_space i)))
    (Class.sup _ (On.inr (t.pad.on_ker i)) (On.inl (On.mono (Frame.on_K ..) r))) (On.mono (t.on_tied i) (Set.union_subset_union_left _ r))
    (((X.vars i).le j).const c) (Class.bot _) o (Class.bot _) Y (((X.vars i).le j).const y) (by rwa [pow_unit])
  rw [pow_unit, sup_bot_eq, sup_bot_eq, excess_bot₂] at q
  have := (R.frame j i).unit_pos; have := Cell.area_pos.2 n; have := rk_nonneg N; have := z.trans a
  have := exc_nonneg Y (t.pad.ker i ⊔ (R.frame j i).K ((X.vars i).var j).pt ψ)
  grw [show exc Y (t.tied R j i) ≤ _ from q, ← b.1, ← mul_one (ε * rk N), ← t.le_one univ i]
  exact le_of_eq (by simp only [Stars.jets, FrameWithGenericSections.size]; field_simp)

end Over

private theorem scale_le {a b u : ℝ} {m n : ℕ} (l : a ≤ b) (p : 0 ≤ u) : m * (n * a / u) ≤ m * (n * b / u) := by gcongr

theorem eventually_narrow (n : ∀ a k, (ν.leaf a).width k < X.narrow v) (l : ∀ k, ν.total k + (v : ℝ)⁻¹ < R.width j k + t.total k) : ∀ᶠ i in X.𝒰,
    (∀ a k, (ν.starSequenceFrame i a).frame.width k ≤ X.narrow v) ∧
      ∀ k, (∑ a, (ν.starSequenceFrame i a).frame.width) k + (v : ℝ)⁻¹ ≤ R.width j k + (∑ a, (t.starSequenceFrame i a).frame.width) k :=
  (eventually_all.2 fun a => eventually_all.2 fun k => (tendsto_pi_nhds.1 (Leaf.tendsto_width _) k).eventually_le_const (n a k)).and <| eventually_all.2 fun k =>
    (((tendsto_pi_nhds.1 ν.tendsto_total k).add_const _).eventually_lt ((tendsto_pi_nhds.1 t.tendsto_total k).const_add _) (l k)).mono fun _ => le_of_lt

variable (R j v) in
structure Suits (w : Width) : Prop where
  narrow (a k) : (ν.leaf a).width k < X.narrow v
  pos (k) : ν.total k + (v : ℝ)⁻¹ < R.width j k + t.total k
  le (k) : (v : ℝ)⁻¹ ≤ R.width j k ∧ (R.width j + (ν.total + (t.total + w))) k < v

theorem eventually_excess_kernel_le (s : t.Suits R j v ν 0) (d : Disjoint ν.pad.sites t.pad.sites) (o : Disjoint R.sites (ν.pad.sites ∪ t.pad.sites))
    (l : G.vol (R.width j + t.total - ν.total) + (v : ℝ)⁻¹ < c) :
    ∀ᶠ i in X.𝒰, ν.pad.n i * (t.pad.n i * exc (t.kern ν R j i) (t.tied R j i) / (R.frame j i).unit) ≤ c := by
  filter_upwards [(ν.sum t d).obey_of_le (by rwa [sites_sum]) j (v := v) (by simpa only [← total.eq_1, total_sum, add_zero] using s.le),
    t.eventually_narrow ν s.narrow s.pos, ((((G.continuous_vol.tendsto _).comp ((t.tendsto_total.const_add (R.width j)).sub ν.tendsto_total)).add_const (v : ℝ)⁻¹).mul
      (ν.tendsto_size.mul t.tendsto_size)).eventually_le_const (u := c) (by simpa)] with i h n l
  have e : ((univ : Finset β).disjSum (∅ : Finset α))ᶜ = (∅ : Finset β).disjSum univ := by ext (_ | _) <;> simp
  replace h := h.kernel_le (univ.disjSum ∅) (by simpa [sum, starSequenceFrame] using n.1) (by simpa only [e, FrameWithGenericSections.width, sum_disjSum, sum_empty, add_zero, zero_add, R.width_eq] using! n.2)
  simp only [e, FrameWithGenericSections.width, FrameWithGenericSections.kernel, FrameWithGenericSections.span, FrameWithGenericSections.frameDiagonalSum, FrameWithGenericSections.unit, sum_disjSum, inf_disjSum, sup_disjSum, sup_insert, sum_empty, inf_empty, sup_empty,
    add_zero, zero_add, inf_top_eq, top_inf_eq, bot_sup_eq, Fintype.prod_sum_type, R.width_eq] at h
  have := (R.frame j i).unit_pos
  simp only [kern, tied, FrameWithGenericSections.frameDiagonalSum, univ_unique, sup_singleton, t.space_eq, core, ← inf_inf]
  refine le_trans (scale_le h this.le) (l.trans_eq' ?_)
  dsimp only [Function.comp, starSequenceFrame, sum, Sum.elim_inl, Sum.elim_inr]; field_simp

theorem eventually_le_excess_kernel_inf (b : X.Leaf) (s : t.Suits R j v ν b.width) (d' : Disjoint t.pad.sites b.star.pad.sites) (d : Disjoint ν.pad.sites (t.sum _ d').pad.sites)
    (o : Disjoint R.sites (ν.pad.sites ∪ (t.sum _ d').pad.sites)) (l : c < G.vol (R.width j + (t.total + b.width) - ν.total) - (v : ℝ)⁻¹) :
    ∀ᶠ i in X.𝒰, c ≤ ν.pad.n i * ((t.sum _ d').pad.n i * exc (t.kern ν R j i ⊓ b.space i) ((t.sum _ d').tied R j i) / (R.frame j i).unit) := by
  filter_upwards [(ν.sum _ d).obey_of_le (by rwa [sites_sum]) j (v := v) (by simpa only [← total.eq_1, total_sum, total_star] using s.le),
    t.eventually_narrow ν s.narrow s.pos, ((((G.continuous_vol.tendsto _).comp (((t.sum _ d').tendsto_total.const_add (R.width j)).sub ν.tendsto_total)).sub_const
      (v : ℝ)⁻¹).mul (ν.tendsto_size.mul (t.sum _ d').tendsto_size)).eventually_const_le (u := c) (by simpa)] with i h n l
  have e : ((univ : Finset β).disjSum (∅ : Finset (α ⊕ Unit)))ᶜ = (∅ : Finset β).disjSum univ := by ext (_ | _) <;> simp
  replace h := h.le_kernel (.disjSum ∅ (univ.disjSum ∅)) (univ.disjSum ∅) (.inr (.inr ())) (by simp) (by ext (_ | _ | _) <;> simp) (by simpa [sum, starSequenceFrame] using n.1)
    (by simpa only [FrameWithGenericSections.width, sum_disjSum, sum_empty, add_zero, zero_add, R.width_eq] using! n.2)
  simp only [e, FrameWithGenericSections.width, FrameWithGenericSections.kernel, FrameWithGenericSections.span, FrameWithGenericSections.frameDiagonalSum, FrameWithGenericSections.unit, sum_disjSum, inf_disjSum, sup_disjSum, sup_insert, sum_empty, inf_empty, sup_empty,
    add_zero, zero_add, inf_top_eq, top_inf_eq, bot_sup_eq, sup_bot_eq, Fintype.prod_sum_type (α₁ := β), R.width_eq] at h
  have := (R.frame j i).unit_pos
  simp only [kern, tied, FrameWithGenericSections.frameDiagonalSum, univ_unique, sup_singleton, t.space_eq, core, ← inf_inf, b.space_eq]
  refine le_trans (l.trans_eq ?_) (scale_le h this.le)
  dsimp only [Function.comp, starSequenceFrame, sum, Sum.elim_inl, Sum.elim_inr]; field_simp

theorem apart (d : Disjoint ν.pad.sites t.pad.sites) (a) : Disjoint (ν.leaf a).star.pad.sites t.pad.sites := d.mono_left (by simpa using ν.subset a)

variable {t ν} (h : t.Over j) (k : ν.Over j) (d : Disjoint ν.pad.sites t.pad.sites) (o : Disjoint R.sites (ν.pad.sites ∪ t.pad.sites))
include h k d o

omit h k in
theorem off_sum (a) : Disjoint R.sites ((ν.leaf a).star.sum t (t.apart ν d a)).pad.sites := o.mono_right (by grw [sites_sum, Leaf.pad_star, ν.subset])

theorem const_kern : ∀ᶠ i in X.𝒰, (X.vars i).const (t.kern ν R j i) := by
  filter_upwards [eventually_all.2 fun a => (sees _ (off_sum d o a)).const] with i c
  refine Class.inf _ (Class.inf _ ((X.vars i).const_space (R.mem i j)) (t.pad.const i)) (Class.inf _ (ν.const_core i) (Class.finsetInf _ fun a _ => ?_))
  simpa only [(Over.sum (t := (ν.leaf a).star) (fun _ => k a) h _).relations_eq_singleFactor, tied_sum] using c a

theorem thin_kern {w : Width} (p : 0 ≤ w) (s : t.Suits R j v ν w)
    (l : c < (G.vol (R.width j + (t.total + w) - ν.total) - (v : ℝ)⁻¹) / G.vol (R.width j + (t.total + w))) : ∀ᶠ i in X.𝒰, ∀ᶠ ψ : Cell G in G.thin,
      c ≤ ν.pad.n i * (t.pad.n i * exc (t.kern ν R j i) (t.pad.ker i ⊔ (R.frame j i).K ((X.vars i).var j).pt ψ) / ((R.frame j i).unit * ψ.area)) := by
  obtain ⟨b, f, rfl, q⟩ : ∃ b : X.Leaf, b.factor = j ∧ b.width = w ∧ Disjoint (R.sites ∪ (ν.pad.sites ∪ t.pad.sites)) b.sites :=
    have ⟨b, f, w⟩ := X.exists_width j p
    have ⟨g, q⟩ := Site.exists_disjoint b.countable (R.countable.union (ν.pad.countable.union t.pad.countable))
    ⟨b.move g, f, w, by rwa [Leaf.move_toPad, Pad.sites_move]⟩
  have d' : Disjoint t.pad.sites b.star.pad.sites := by rw [b.pad_star]; sites
  have e : (t.sum _ d').pad.sites = t.pad.sites ∪ b.sites := by rw [sites_sum, b.pad_star]
  have z : 0 < G.vol (R.width j + (t.total + b.width)) := G.vol_pos ((R.width_pos j).add (add_nonneg (sum_nonneg fun _ _ => Leaf.width_nonneg _) p))
  obtain ⟨ε, p, l⟩ := (((show Continuous fun ε => (G.vol (R.width j + (t.total + b.width)) + ε) * (c + ε * 2 ^ #(univ : Finset β)) by fun_prop).tendsto' 0 _
    (by simp)).eventually_lt_const ((lt_div_iff₀' z).1 l)).exists_gt
  filter_upwards [t.eventually_le_excess_kernel_inf ν b s d' (by rw [e]; sites) (by rw [e]; sites) l, ν.mul_rk_le univ, const_kern h k d o,
    (h.sum (ν := b.star) (fun _ => f) d').thin_le (R := R) (by rw [e]; sites) (lt_add_of_pos_right _ p) p] with i l n y x
  filter_upwards [x] with ψ x
  replace x := x _ _ (ν.const_core i) (Class.inf _ y (b.const i)) (by rw [e]; sites [ν.on_core i]) (by
    rw [pad_sum, Pad.mul_space, b.pad_star, kern]; order)
  have r := (Tuple.subset_sites _ j).trans (R.subset i)
  have m : (t.sum _ d').pad.n i * exc (t.kern ν R j i ⊓ b.space i) ((t.sum _ d').pad.ker i ⊔ (R.frame j i).K ((X.vars i).var j).pt ψ) ≤
      t.pad.n i * exc (t.kern ν R j i) (t.pad.ker i ⊔ (R.frame j i).K ((X.vars i).var j).pt ψ) := by
    rw [pad_sum, Pad.mul_ker, Pad.mul_n, b.pad_star, sup_right_comm, excess_inf_sup_of_on_compl₂ (t.on_kern ν i)
      (Class.sup _ (On.inr (On.inr (t.pad.on_ker i))) (On.inl (Frame.on_K ..))) (On.compl (b.on_space i) (by sites)) (On.compl (b.on_ker i) (by sites)),
      Nat.cast_mul, mul_mul_mul_comm, b.exc_space_ker_eq_size]
    exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (exc_nonneg ..)) (b.le_one i)
  have := (R.frame j i).unit_pos; have := ψ.area_nonneg
  rw [total_sum, total_star] at x
  grw [x, m, mul_left_comm, mul_add (ν.pad.n i : ℝ), mul_left_comm _ ε, core, n] at l
  exact le_of_add_le_add_right (le_of_mul_le_mul_left l (by positivity))

end Star
end SteinbergForms.Twigs.Stage
