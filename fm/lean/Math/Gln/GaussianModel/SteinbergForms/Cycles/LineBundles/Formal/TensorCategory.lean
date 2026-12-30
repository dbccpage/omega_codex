import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.LatticesWithDenominators

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Maass Set Equiv Filter Topology
open GaussianFoundations.Laurent (Op)
open scoped Matrix Pointwise

variable {K : Lin} [Tensor K] {G : DimGroup} {ι a b : Type} [Fintype ι] [DecidableEq ι] [Fintype a] [Fintype b] {B : Base K G ι} {X Y : Gen K} {f f' : Op K}
  {v w : ι → Width} {U : Set Site} {g : Perm Site}

set_option linter.unusedSectionVars false

namespace Base

theorem exists_cancel {x : a → Op K} (p : B.Pos X w) (c : U.Countable) (d : Disjoint U X.sites) : ∃ r : (Op K)ˣ, On Uᶜ r.1.graph ∧ ∀ {L M} k,
    (∃ v, B.Pos L.2 v) → (∃ v, B.Pos M.2 v) → support L ∪ support M ⊆ U → B.Maps (L * pair X) (M * pair X) (x k) → B.Maps L M (r⁻¹.1 * (x k * r)) := by
  obtain ⟨P, s, p, i, dp, os⟩ := p.exists_off c d
  obtain ⟨W, cw, ow⟩ := exists_on_family fun k => (s⁻¹.1 * (x k * s)).graph
  obtain ⟨Q, q, dq⟩ := B.exists_star p.nonneg ((c.union cw).union P.countable)
  obtain ⟨u, u', o, o', j⟩ := (exch q p (by sites)).exists_off ((c.union cw).mono (sdiff_subset (t := P.sites))) (by sites)
  refine ⟨s * u, op_mul os (by sites), fun {L M} k l m sub h => ?_⟩
  have iso {L} (l) (sub : support L ⊆ U) := (j.trans i).isIso.twist (N := L) l (by simp only [support_pair]; sites)
    (op_mul (by sites) (op_mul (op_inv (by sites)) (by sites)))
  simp only [mul_comm (pair _)] at iso
  refine .of_twist ?_ q.pos m (by sites) (by simpa [mul_assoc] using op_mul (op_inv (u := u) (by sites)) (op_mul (y := u.1) (On.compl (ow k) (by sites)) (by sites)))
  convert ((iso l (by sites)).1.trans h).trans (iso m (by sites)).2 using 1
  simpa [mul_assoc] using congr(u⁻¹.1 * $((commute (y := u'.1) (ow k) (by sites)).eq) * u'⁻¹.1 * u)

theorem IsIso.cancel {L M u} (h : B.IsIso (L * pair X) (M * pair X) u) (p : B.Pos X w) (l : ∃ v, B.Pos L.2 v) (m : ∃ v, B.Pos M.2 v)
    (d : Disjoint (support L ∪ support M) X.sites) : ∃ u, B.IsIso L M u :=
  have ⟨r, _, k⟩ := exists_cancel (x := ![u.1, u⁻¹.1]) p ((countable_support L).union (countable_support M)) d
  ⟨r⁻¹ * (u * r), k 0 l m le_rfl h.1, by simpa [mul_assoc] using k 1 m l (union_comm ..).le h.2⟩

variable (B) in
@[ext] structure Line where
  pre : Gen K × Gen K
  width : ι → Width
  ok : Prop
  valid : ok → B.Valid pre width

variable (B) in
@[simps -fullyApplied] def line (X : Gen K) (w : ι → Width) : B.Line := ⟨pair X, w, B.Pos X w, Pos.valid⟩

variable {L M N : B.Line}

namespace Line

def sites (L : B.Line) : Set Site := support L.pre

instance instOne : One B.Line := ⟨1, 0, True, fun _ => IsStar.one.pos.valid⟩

instance instMul : Mul B.Line := ⟨fun L M => ⟨_, _, L.ok ∧ M.ok ∧ Disjoint L.sites M.sites, fun h => (L.valid h.1).mul (M.valid h.2.1) h.2.2⟩⟩

instance : SMul (Perm Site) B.Line := ⟨fun g L => ⟨_, _, L.ok, fun h => (L.valid h).smul g⟩⟩

theorem countable (L : B.Line) : L.sites.Countable := countable_support _
theorem wellFormed_mul_iff : (L * M).ok ↔ L.ok ∧ M.ok ∧ Disjoint L.sites M.sites := .rfl
@[simp] theorem one_ok₂ : (1 : B.Line).ok := trivial
@[simp] theorem sites_one : (1 : B.Line).sites = ∅ := union_self _
@[simp] theorem sites_mul : (L * M).sites = L.sites ∪ M.sites := support_mul
@[simp] theorem sites_smul : (g • L).sites = g '' L.sites := support_smul
@[simp] theorem sites_line : (B.line X w).sites = X.sites := support_pair
@[simp] theorem width_one : (1 : B.Line).width = 0 := rfl
@[simp] theorem width_mul : (L * M).width = L.width + M.width := rfl

instance : CommMonoid B.Line where
  mul_assoc _ _ _ := Line.ext (mul_assoc ..) (add_assoc ..) (by simp only [wellFormed_mul_iff, sites_mul, disjoint_union_left, disjoint_union_right, eq_iff_iff]; tauto)
  one_mul _ := Line.ext (one_mul _) (zero_add _) (by simp [wellFormed_mul_iff])
  mul_one _ := Line.ext (mul_one _) (add_zero _) (by simp [wellFormed_mul_iff])
  mul_comm L _ := Line.ext (mul_comm ..) (add_comm ..) (by simp only [wellFormed_mul_iff, disjoint_comm (a := L.sites), and_left_comm])

instance : MulDistribMulAction (Perm Site) B.Line where
  one_smul _ := Line.ext (one_smul ..) rfl rfl
  mul_smul _ _ _ := Line.ext (mul_smul ..) rfl rfl
  smul_one g := Line.ext (smul_one g) rfl rfl
  smul_mul g _ _ := Line.ext (smul_mul' ..) rfl (propext (and_congr .rfl (and_congr .rfl (by simp only [sites_smul, disjoint_image_iff g.injective]))))

theorem smul_eq (h : ∀ s ∈ L.sites, g s = s) : g • L = L := Line.ext (smul_of_support h) rfl rfl

def Hom (L M : B.Line) : AddSubgroup (Op K) where
  carrier := {f | B.Maps L.pre M.pre f ∧ (f ≠ 0 → L.ok ∧ M.ok)}
  zero_mem' := by simp [Maps, Sec]
  add_mem' {f f'} h k := have ⟨_, c, _, _⟩ := Site.exists_large ((eventually_on f.graph).and (eventually_on f'.graph))
    ⟨.of_fresh c fun E w p _ _ a m ν n => by
      simpa only [add_mul, mul_add] using add_mem (h.1 E w p (by sites) (by sites) a m ν n) (k.1 E w p (by sites) (by sites) a m ν n),
      fun n => by by_cases z : f = 0; exacts [k.2 (by simpa [z] using n), h.2 z]⟩
  neg_mem' h := ⟨fun E w p d o => by simpa [Sec] using h.1 E w p d (by simpa using op_neg o), by simpa using h.2⟩

theorem mem_hom (l : L.ok) (m : M.ok) : f ∈ L.Hom M ↔ B.Maps L.pre M.pre f := and_iff_left fun _ => ⟨l, m⟩

theorem comp_mem (k : f' ∈ M.Hom N) (h : f ∈ L.Hom M) : f' * f ∈ L.Hom N :=
  ⟨h.1.trans k.1, fun n => ⟨(h.2 (right_ne_zero_of_mul n)).1, (k.2 (left_ne_zero_of_mul n)).2⟩⟩

theorem smul_mem (g : Perm Site) (h : f ∈ L.Hom M) : g • f ∈ (g • L).Hom (g • M) := ⟨h.1.smul g, fun n => h.2 (right_ne_zero_of_smul n)⟩

theorem twist_mem (h : f ∈ L.Hom M) (n : N.ok) (d : Disjoint (L.sites ∪ M.sites) N.sites) (o : On N.sitesᶜ f.graph) : f ∈ (L * N).Hom (M * N) :=
  ⟨h.1.twist (N.valid n).pos d o, fun z => ⟨⟨(h.2 z).1, n, by sites⟩, (h.2 z).2, n, by sites⟩⟩

theorem twist_iff (l : (L * N).ok) (m : (M * N).ok) (o : On N.sitesᶜ f.graph) : f ∈ (L * N).Hom (M * N) ↔ f ∈ L.Hom M := by
  obtain ⟨⟨l, n, a⟩, m, -, b⟩ := And.intro l m
  refine ⟨fun h => (mem_hom l m).2 ?_, (twist_mem · n (a.union_left b) o)⟩
  obtain ⟨W, s, c, o⟩ := On.exists_countable o
  obtain ⟨C, X, _, u, p, x, d, i, e, q⟩ := (N.valid n).exists_off ((L.countable.union M.countable).union c) (show Disjoint _ N.sites by sites)
  unfold sites at a b e q
  have j := i.twist (L.valid l).pos (by simp only [support_mul, support_pair]; sites) (by sites)
  have k := i.twist (M.valid m).pos (by simp only [support_mul, support_pair]; sites) (by sites)
  rw [mul_comm, mul_comm (_ * _), ← mul_assoc] at j k
  have := (j.1.trans (Maps.twist (L := L.pre * N.pre) (M := M.pre * N.pre) h.1 ⟨_, p⟩ (by simp only [support_mul, support_pair]; sites)
    (by rw [support_pair]; sites))).trans k.2
  rw [commute (On.inr o) q, Units.inv_mul_cancel_left] at this
  exact this.of_twist x.pos (M.valid m).pos (by sites) (by sites)

theorem exists_conj (h : f ∈ (L * N).Hom (L * N)) (l : L.ok) (n : N.ok) (s : L.sites ⊆ U) (c : U.Countable) (d : Disjoint U N.sites) :
    ∃ r : (Op K)ˣ, r⁻¹.1 * (f * r) ∈ L.Hom L ∧ On Uᶜ r.1.graph := by
  obtain ⟨W, cw, o⟩ := exists_on f.graph
  obtain ⟨C, X, _, u, p, x, j, i, e, q⟩ := (N.valid n).exists_off ((c.union cw).mono sdiff_subset) disjoint_sdiff_left
  unfold sites at s d
  have pl := (L.valid l).pos
  replace i := i.twist pl (by simp only [support_mul, support_pair]; sites) (by sites)
  rw [mul_comm, mul_comm (_ * _), ← mul_assoc] at i
  obtain ⟨r, or, k⟩ := exists_cancel (x := fun _ : Unit => u⁻¹.1 * (f * u.1)) x.pos c (by sites)
  exact ⟨u * r, (mem_hom l l).2 (by simpa [mul_assoc] using k () pl pl (by sites) ((i.1.trans (Maps.twist (L := L.pre * N.pre) (M := L.pre * N.pre) h.1 ⟨_, p⟩
    (by simp only [support_mul, support_pair]; sites) (by rw [support_pair]; sites))).trans i.2)), op_mul (by sites) or⟩

theorem exists_isIso (l : L.ok) (m : M.ok) (w : L.width = M.width) : ∃ u, B.IsIso L.pre M.pre u := by
  wlog d : Disjoint L.sites M.sites generalizing L M
  · obtain ⟨g, d⟩ := Site.exists_disjoint L.countable (L.countable.union M.countable)
    rw [← sites_smul, disjoint_union_left] at d
    obtain ⟨⟨_, i⟩, _, j⟩ := And.intro (this (M := g • L) l l rfl d.1) (this (M := g • L) m l w.symm d.2)
    exact ⟨_, i.trans j.symm⟩
  replace l := L.valid l; replace m := w ▸ M.valid m
  unfold sites at d
  generalize L.pre = L, M.pre = M at l m d
  obtain ⟨D, Y, b, _, pd, y, dd, j, e, o⟩ := m.exists_off (countable_support L) d
  obtain ⟨W, s, cw, o⟩ := On.exists_countable o
  obtain ⟨C, X, a, _, pc, x, dc, i, f, q⟩ := l.exists_off (((countable_support M).union (D.countable.union Y.countable)).union cw) (by sites)
  obtain ⟨_, k, -⟩ := (x.pos.mul pd (by sites)).exists_iso (add_right_comm _ b a ▸ y.pos.mul pc (by sites)) countable_empty (by simp)
  replace i := i.twist (N := pair D) ⟨_, pd⟩ (by simp only [support_mul, support_pair]; sites) (by rw [support_pair]; sites)
  replace j := j.twist (N := pair C) ⟨_, pc⟩ (by simp only [support_mul, support_pair]; sites) (by rw [support_pair]; sites)
  simp only [mul_assoc, ← map_mul, mul_comm D] at i j
  obtain ⟨E, u, p, d, i⟩ : ∃ E u, B.Pos E (a + b) ∧ Disjoint (support L ∪ support M) E.sites ∧ B.IsIso (L * pair E) (M * pair E) u :=
    ⟨_, _, pc.mul pd (by sites), by rw [Gen.sites_mul]; sites, (i.symm.trans k.isIso).trans j⟩
  exact i.cancel p l.pos m.pos d

def Iso (L M : B.Line) (u : (Op K)ˣ) : Prop := u.1 ∈ L.Hom M ∧ u⁻¹.1 ∈ M.Hom L

theorem Iso.twist {u} (h : L.Iso M u) (n : N.ok) (d : Disjoint (L.sites ∪ M.sites) N.sites) (o : On N.sitesᶜ u.1.graph) : (L * N).Iso (M * N) u :=
  ⟨twist_mem h.1 n d o, twist_mem h.2 n (by sites) (op_inv o)⟩

theorem exists_iso (l : L.ok) (m : M.ok) (w : L.width = M.width) (c : U.Countable) (d : Disjoint U (L.sites ∪ M.sites)) : ∃ u, L.Iso M u ∧ On Uᶜ u.1.graph := by
  obtain ⟨u, i⟩ := exists_isIso l m w
  obtain ⟨g, f, -, o⟩ := exists_move (x := Empty.elim) c (L.countable.union M.countable) d nofun fun _ : Unit => u.1
  replace i := i.smul g
  rw [smul_of_support fun s m => f s (.inl m), smul_of_support fun s m => f s (.inr m)] at i
  exact ⟨_, i.imp (mem_hom l m).2 (mem_hom m l).2, o ()⟩

theorem exists_star (l : L.ok) (p : 0 ≤ L.width) (c : U.Countable) (d : Disjoint U L.sites) :
    ∃ X u, IsStar B.twigs X L.width ∧ Disjoint U X.sites ∧ (B.line X L.width).Iso L u ∧ On Uᶜ u.1.graph :=
  have ⟨X, x, e⟩ := B.exists_star p c
  have ⟨u, i⟩ := exists_iso (L := B.line X _) x.pos l rfl c (by simp [d, e])
  ⟨X, u, x, e, i⟩

end Line

open Line

theorem line_one : B.line 1 0 = 1 := Line.ext rfl rfl (eq_true IsStar.one.pos)

theorem line_mul (x : B.Pos X v) (y : B.Pos Y w) (d : Disjoint X.sites Y.sites) : B.line (X * Y) (v + w) = B.line X v * B.line Y w :=
  Line.ext (map_mul pair ..) rfl (by simp [wellFormed_mul_iff, x.mul y d, *])

theorem mem_line (x : B.Pos X v) (y : B.Pos Y w) : f ∈ (B.line X v).Hom (B.line Y w) ↔ B.Sends X Y f := (mem_hom x y).trans maps_pair

theorem hom_line (y : B.Pos Y w) : Line.Hom 1 (B.line Y w) = B.cl Y.ops := by ext; simp [← line_one, mem_line IsStar.one.pos y, Sends]

variable (B) in
theorem exists_line (w) (c : U.Countable) : ∃ L : B.Line, L.ok ∧ L.width = w ∧ Disjoint U L.sites := by
  have off {w} {U : Set Site} (c : U.Countable) : (∃ L : B.Line, L.ok ∧ L.width = w) → ∃ L : B.Line, L.ok ∧ L.width = w ∧ Disjoint U L.sites := fun ⟨L, l, w⟩ =>
    have ⟨g, d⟩ := Site.exists_disjoint L.countable c; ⟨g • L, l, w, by rwa [sites_smul]⟩
  let S : AddSubmonoid (ι → Width) := ⟨⟨{w | ∃ L : B.Line, L.ok ∧ L.width = w}, fun ⟨L, l, a⟩ h =>
    have ⟨M, m, b, d⟩ := off L.countable h; ⟨L * M, ⟨l, m, d⟩, congr($a + $b)⟩⟩, 1, trivial, rfl⟩
  obtain ⟨⟨X, x, -⟩, _, ⟨α, _, t, f, -, e⟩, -⟩ := And.intro (B.exists_star (posPart_nonneg w) c) (B.exists_star (negPart_nonneg w) c)
  refine off c (show w ∈ S from ?_)
  rw [← posPart_sub_negPart w, ← e, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact add_mem ⟨B.line X _, x.pos, rfl⟩ (sum_mem fun a _ => have ⟨_, v⟩ := exists_inverse (f.mem a); ⟨⟨_, _, True, fun _ => v⟩, trivial, rfl⟩)

theorem exists_unit (l : L.ok) (m : M.ok) (w : L.width ≤ M.width) : ∃ f ∈ L.Hom M, IsUnit f := by
  obtain ⟨X, p, d⟩ := B.exists_star (sub_nonneg.2 w) L.countable
  obtain ⟨x, n, u⟩ := p.exists_unit
  obtain ⟨v, i, -⟩ := Line.exists_iso (L := B.line X _ * L) ⟨p.pos, l, by simpa using d.symm⟩ m (sub_add_cancel ..) countable_empty (by simp)
  exact ⟨_, comp_mem i.1 (one_mul L ▸ twist_mem ((hom_line p.pos).ge (subset_cl n)) l (by simpa using d.symm) (On.compl (X.on n) d) :), v.isUnit.mul u⟩

end Base

theorem IsStar.le_size (h : IsStar B.twigs X w) (n) (f : Matrix a b (Op K)) : widthVolume G (root n + w) * marking₂ f ≤ (B.len n).size ((f *ᵥ ·) '' axes fun _ => X.ops) := by
  classical
  obtain ⟨bdd, e⟩ := Length.size_axes fun _ : b => h.bdd n
  have := h.volume_root_add_pos n
  replace e := e.ge.trans (Length.size_le (r := (B.len n).size ((f *ᵥ ·) '' axes fun _ => X.ops) + widthVolume G (root n + w) * (Fintype.card b - marking₂ f)) fun x l => by
    grw [B.len_le n f h fun p q => ?_, (bdd.image f).1.le ((cols_mul ..).trans_subset (image_mono l))]
    · simp only [marking₂, mat_mul, Lin.Map.image_comp]
      grw [(mat f).rk_image ((mat x).image ⊤), excess_eq_rank_sub_rank_inf₂, sub_sub_cancel, inf_le_right, eq_sub_of_add_eq (mat f).rk_ker_add_range, Nat.card_eq_fintype_card]
    obtain ⟨j, y, m, e⟩ := mem_iUnion.1 (l ⟨q, rfl⟩)
    rw [← show _ = x p q from congrFun e p]; by_cases k : p = j <;> simp [k, m]).2
  simp only [h.size, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e; linarith

theorem le_of_volume_root_add_le (p : 0 ≤ w) (q : 0 ≤ v) (h : ∀ e ≥ 0, widthVolume G (root 0 + (v + e)) ≤ widthVolume G (root 0 + (w + e))) : v ≤ w := fun j k => by
  have lim (w : ι → Width) : Tendsto (fun t : ℝ => widthVolume G (root 0 + (w + fun a b => if (a, b) = (j, k) then 0 else t)) *
      ∏ s, (if s = (j, k) then 1 else t⁻¹) ^ G.m) atTop (𝓝 (∏ s, (if s = (j, k) then 1 + w j k else 1) ^ G.m)) := by
    simp only [widthVolume, DimGroup.vol, ← Fintype.prod_prod_type', ← Finset.prod_mul_distrib, ← mul_pow]
    refine tendsto_finsetProd _ fun s _ => .pow ?_ _
    by_cases e : s = (j, k) <;> simp [e, root, -Prod.mk.injEq]
    exact (by simpa using (tendsto_inv_atTop_zero.const_mul (1 + w s.1 s.2)).add_const 1 : Tendsto (fun t : ℝ => (1 + w s.1 s.2) * t⁻¹ + 1) _ _).congr'
      ((eventually_ne_atTop 0).mono fun t n => by field_simp; ring)
  have := le_of_tendsto_of_tendsto (lim v) (lim w) ((eventually_ge_atTop 0).mono fun t z =>
    mul_le_mul_of_nonneg_right (h _ fun _ _ => by dsimp; positivity) (Finset.prod_nonneg fun _ _ => by positivity))
  simp only [Finset.prod_pow, Fintype.prod_ite_eq'] at this
  exact le_of_add_le_add_left (le_of_pow_le_pow_left₀ G.m_pos.ne' (add_nonneg zero_le_one (p j k)) this)

variable [Complete K] [IsRich K]

theorem IsStar.size_le (h : IsStar B.twigs X w) (n) {f : Matrix a b (Op K)} {S : Set (b → Op K)} (l : ∀ v ∈ S, ∀ p, (f *ᵥ v) p ∈ B.cl X.ops) :
    (B.len n).size ((f *ᵥ ·) '' S) ≤ widthVolume G (root n + w) * marking₂ f := by
  obtain ⟨C, -, i⟩ := rich_top.exists_isCompl (X := (mat f).range) (le_baseConstantPart trivial)
  obtain ⟨g, z, rfl, -⟩ := exists_mat_eq rich_top countable_empty trivial trivial (by simp) (by simp) (rk_add_of_isCompl i)
  replace z : g * f = 0 := mat_injective (Lin.Map.ext fun v => by rw [mat_mul, mat_zero]; exact Lin.Map.mem_preimage.1 (z.ge (Lin.Map.mem_image.2 ⟨v, trivial, rfl⟩)))
  obtain ⟨bdd, e⟩ := Length.size_axes fun _ : a => h.bdd n
  obtain ⟨bdd, le⟩ := bdd.of_cl le_rfl
  have k := bdd.kernel (B := (f *ᵥ ·) '' S) (image_subset_iff.2 fun v m => Length.mem_cl_axes (l v m · n)) g
  grw [Length.size_zero (S := _ '' (_ '' _)) (by simp [z]), le, e, ← ((bdd.image g).1.subset (image_mono Length.subset_cl)).2, ← h.le_size, marking₂,
    eq_sub_of_add_eq' (rk_add_of_isCompl i)] at k
  simp only [h.size, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card] at k; unfold marking₂; linarith

namespace Base
open Line
variable {L M : B.Line}

theorem width_le (h : f ∈ L.Hom M) (z : f ≠ 0) : L.width ≤ M.width := by
  obtain ⟨U, c, o⟩ := exists_on f.graph
  obtain ⟨N, n, w, d⟩ := B.exists_line (-L.width ⊔ -M.width) ((L.countable.union M.countable).union c)
  replace h := twist_mem h n (by sites) (by sites)
  obtain ⟨X, u, x, -, i, -⟩ := Line.exists_star (h.2 z).1 (neg_le_iff_add_nonneg'.1 (w ▸ le_sup_left)) countable_empty (by simp)
  obtain ⟨Y, v, y, -, j, -⟩ := Line.exists_star (h.2 z).2 (neg_le_iff_add_nonneg'.1 (w ▸ le_sup_right)) countable_empty (by simp)
  obtain ⟨f, h, z⟩ : ∃ f, B.Sends X Y f ∧ f ≠ 0 := ⟨_, (mem_line x.pos y.pos).1 (comp_mem j.2 (comp_mem h i.1)), by simpa⟩
  obtain ⟨V, c, o⟩ := exists_on f.graph
  refine le_of_add_le_add_right (le_of_volume_root_add_le (G := G) y.nonneg x.nonneg fun e p => ?_)
  obtain ⟨E, e, d⟩ := B.exists_star p ((X.countable.union Y.countable).union c)
  refine le_of_mul_le_mul_right (((x.mul e (by sites)).le_size 0 (row fun _ : Unit => f)).trans ((y.mul e (by sites)).size_le 0 fun v i _ => ?_))
    ((rk_nonneg _).lt_of_ne' fun e => z congr($((matrixRank_eq_zero_iff _).1 e) () ()))
  obtain ⟨_, s, m, rfl⟩ := mem_iUnion.1 i
  simpa using cl_twist h (by sites) (by sites) s m

theorem exists_regular_one (h : f ∈ B.cl {1}) : ∃ g ∈ B.cl {1}, f * g * f = f := by
  obtain ⟨⟨C, a, i⟩, D, b, j⟩ := And.intro (B.rich.exists_isCompl (X := f.ker) (B.le_old trivial)) (B.rich.exists_isCompl (X := f.range) (B.le_old trivial))
  obtain ⟨c, rfl, rfl, k⟩ := exists_mat_eq B.rich countable_empty a b (by simp) (by simp) (by
    have a := rk_add_of_isCompl i; have b := rk_add_of_isCompl j; simp at a b ⊢; linarith)
  have zero {x y} (e : f x + c () () y = 0) : f x = 0 := congrFun (j.inf_eq_bot.le (x := fun _ => f x)
    ⟨by simp, (range_mat_unit c).ge (Op.mem_range.2 ⟨-y, by rw [map_neg, neg_eq_of_add_eq_zero_left e]⟩)⟩) ()
  have inj : (f + c () ()).ker = ⊥ := bot_unique fun x m => have e := zero (Op.mem_ker.1 m)
    i.inf_eq_bot.le (Lin.Sub.mem_inf.2 ⟨Op.mem_ker.2 e, by simpa [e, Laurent.unit_fun_eq] using m⟩)
  obtain ⟨u, e⟩ := isUnit_of_norm (sub_nonpos.1 (Op.rk_ker.symm.trans (rk_eq_zero.2 inj)).le)
  refine ⟨u⁻¹.1, (IsStar.one.subset_iff (S := {_})).2 (fun n => ?_) rfl, Op.ext fun x => sub_eq_zero.1 ((map_sub f ..).symm.trans (zero (y := u⁻¹.1 (f x)) ?_))⟩
  · obtain ⟨b, l⟩ := Length.le_iff.1 ((IsStar.one.subset_iff (S := {u.1})).1 (singleton_subset_iff.2 (e ▸ add_mem h
      (one_mul (c () ()) ▸ mul_const_mem (subset_cl (mem_singleton 1)) (k ..).1))) n)
    simpa [Length.le_iff, ← ones_smul, smul_set_insert, pair_comm] using (b.image (row fun _ : Unit => u⁻¹.1)).imp_right (le_trans · l)
  rw [map_sub, sub_add_eq_add_sub, sub_eq_zero]; exact DFunLike.congr_fun (e ▸ u.mul_inv :) (f x)

theorem exists_regular (h : f ∈ L.Hom M) (w : L.width = M.width) : ∃ g ∈ M.Hom L, f * g * f = f := by
  by_cases z : f = 0
  · exact ⟨0, zero_mem _, by simp [z]⟩
  obtain ⟨l, m⟩ := h.2 z
  obtain ⟨u, i, -⟩ := Line.exists_iso m l w.symm countable_empty (by simp)
  suffices ∀ f ∈ L.Hom L, ∃ g ∈ L.Hom L, f * g * f = f from have ⟨g, m, e⟩ := this _ (comp_mem i.1 h); ⟨_, comp_mem m i.1, by simpa [mul_assoc] using e⟩
  intro f h
  obtain ⟨U, c, o⟩ := exists_on f.graph
  obtain ⟨N, n, w, d⟩ := B.exists_line (-L.width) (L.countable.union c)
  obtain ⟨v, j, -⟩ := Line.exists_iso (M := L * N) one_ok₂ ⟨l, n, by sites⟩ (by simp [w]) countable_empty (by simp)
  have one : Line.Hom (1 : B.Line) 1 = B.cl {1} := line_one (B := B) ▸ hom_line (B := B) IsStar.one.pos
  obtain ⟨g, m, e⟩ := exists_regular_one (one.le (comp_mem j.2 (comp_mem (twist_mem h n (by sites) (by sites)) j.1)))
  obtain ⟨r, m, q⟩ := exists_conj (comp_mem j.1 (comp_mem (one.ge m) j.2)) l n subset_union_left (L.countable.union c) d
  have k := commute (On.inr o) q
  exact ⟨_, m, by simpa [mul_assoc, k.eq, k.units_inv_right.left_comm] using congr(r⁻¹.1 * v * $e * v⁻¹.1 * r)⟩

variable (B) in
def lines : Lines K (ι × Fin 2) where
  const := B.const
  Line := B.Line
  IsLine := ok
  sites := Line.sites
  width L s := L.width s.1 s.2
  Hom := Line.Hom
  rich := B.rich
  isLine_one := trivial
  isLine_mul := .rfl
  isLine_smul _ := id
  countable := Line.countable
  sites_one := sites_one
  sites_mul _ _ := sites_mul
  sites_smul _ _ := sites_smul
  smul_eq := Line.smul_eq
  width_mul _ _ := rfl
  width_smul _ _ := rfl
  const_mem l c o := (mem_hom l l).2 (.const c o)
  comp_mem := comp_mem
  smul_mem := Line.smul_mem
  twist_mem := twist_iff
  exists_line w := (B.exists_line (fun j k => w (j, k)) countable_empty).imp fun _ h => ⟨h.1, by rw [h.2.1]⟩
  exists_unit l m w := exists_unit l m fun j k => w (j, k)
  regular h w := exists_regular h (funext₂ fun j k => congrFun w (j, k))
  width_le h z := ⟨(h.2 z).1, (h.2 z).2, fun _ => width_le h z ..⟩

end Base
end SteinbergForms.Twigs
