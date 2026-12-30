import Gln.GaussianModel.SteinbergForms.Canonical.Forms.RationalLineBundles
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.Koszul

noncomputable section
namespace SteinbergForms.Canonical.Forms
open Matrix Finset Filter Topology GaussianFoundations GaussianFoundations.Laurent Round Move

set_option linter.unusedSectionVars false

variable {m : ℕ} {A : Type} [Ring A] [Sited A]

instance : Supported A := ⟨fun x => (Nominal.lies x).imp fun _ h => h.2⟩

theorem _root_.SteinbergForms.Round.Move.Supports.lies {α : Type} [MulAction Laurent.Sym α] {U} {x : α} (h : Supports U x) : Lies U x := ⟨_, le_rfl, h⟩

variable [Filtered A]

@[simps] def Len.placed (L : Len m A) (inv : ∀ {a b : Type} [Fintype a] [Fintype b] (g : Laurent.Sym) (v) (f : Matrix a b A), L.len v (g • f) = L.len v f)
    (𝒮 : Placed (Fin 2)) (φ : 𝒮.R →+* A) (smul : ∀ (g : Laurent.Sym) x, φ (g • x) = g • φ x)
    (mem : ∀ {L E x}, x ∈ 𝒮.Hom L E → φ x ∈ form (𝒮.width E - 𝒮.width L)) : Length 𝒮.bundles where
  len E f := L.len (𝒮.width <| E ·) (f.map φ)
  left _ _ := by rw [Matrix.map_mul]; exact L.left ..
  right h _ := by rw [Matrix.map_mul]; exact L.right _ fun i j => mem (h i j)
  blocks {_ _ _ _ _ _ _ _ E _ E' _ f g h} _ _ _ := by
    rw [show (𝒮.width <| Sum.elim E E' ·) = _ from Sum.comp_elim ..]
    have k := L.blocks (𝒮.width <| E ·) (𝒮.width <| E' ·) (f.map φ) (g.map φ)
    simpa [fromBlocks_map] using! And.intro ((k 0).1.antisymm (k 0).2) (k (h.map φ)).2
  move {_ _ _ _ E _ f} g _ := by
    obtain ⟨p, e⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => g.eventually_act (α := 𝒮.R) (f i j)).exists
    exact (congrArg₂ _ (funext fun _ => 𝒮.bundles.width_smul g _) (Matrix.ext fun i j => (congrArg φ (e i j)).trans (smul ..))).trans (inv p _ (f.map φ))

variable [Space A m] [Constants A] [Common A]

variable (A) in
@[ext] structure Line where
  sites : Set Site
  width : Width
  val : R A
  countable : sites.Countable
  lies : Lies sites val

namespace Line
variable (L E : Line A) (g : Laurent.Sym)

open Classical in
instance instMul : Mul (Line A) := ⟨fun L E => ⟨L.sites ∪ E.sites, L.width + E.width, if Disjoint L.sites E.sites then L.val * E.val else 0, L.countable.union E.countable, by
  split; exacts [(sited _ _).mul_mem (L.lies.mono (by simp)) (E.lies.mono (by simp)), .of_fixed smul_zero]⟩⟩
instance instOne : One (Line A) := ⟨∅, 0, 1, by simp, .of_fixed smul_one⟩
instance : SMul Laurent.Sym (Line A) := ⟨fun g L => ⟨_, L.width, _, L.countable.image _, L.lies.image g⟩⟩

open Classical in
@[simp] theorem mul_def : (L * E).sites = L.sites ∪ E.sites ∧ (L * E).width = L.width + E.width ∧
    (L * E).val = if Disjoint L.sites E.sites then L.val * E.val else 0 := ⟨rfl, rfl, rfl⟩
@[simp] theorem one_def : (1 : Line A).sites = ∅ ∧ (1 : Line A).width = 0 ∧ (1 : Line A).val = 1 := ⟨rfl, rfl, rfl⟩
@[simp] theorem smul_def : (g • L).sites = g '' L.sites ∧ (g • L).width = L.width ∧ (g • L).val = g • L.val := ⟨rfl, rfl, rfl⟩

instance : CommMonoid (Line A) where
  mul_assoc _ _ _ := by ext1 <;> simp [Set.union_assoc, add_assoc, mul_assoc]; split_ifs <;> simp_all
  one_mul _ := by ext1 <;> simp
  mul_one _ := by ext1 <;> simp
  mul_comm L E := by
    ext1 <;> simp [Set.union_comm, add_comm]
    classical exact ite_congr (propext disjoint_comm) (fun h => Sited.commute (L.lies.apart E.lies h.symm)) fun _ => rfl

instance : MulDistribMulAction Laurent.Sym (Line A) where
  one_smul _ := by ext1 <;> simp
  mul_smul _ _ _ := by ext1 <;> simp [mul_smul, Set.image_image]
  smul_one _ := by ext1 <;> simp
  smul_mul g _ _ := by ext1 <;> simp [Set.image_union]; congr 1; simp [Set.disjoint_image_iff g.injective]

def unit : (R A)ˣ := Function.invFun Units.val L.val

def Good : Prop := L.val = L.unit ∧ IsLine L.unit L.width

variable {L E} {q : (R A)ˣ}

theorem unit_eq (h : L.val = q) : L.unit = q := by rw [unit, h, Function.leftInverse_invFun Units.val_injective]

@[simp] theorem unit_one : (1 : Line A).unit = 1 := unit_eq rfl

theorem good (h : L.val = q) (k : IsLine q L.width) : L.Good ∧ L.unit = q := by simp [Good, unit_eq h, *]

variable [Spanning A] [NeZero m]

theorem Good.one : (1 : Line A).Good := (good rfl .one).1
theorem Good.smul (h : L.Good) : (g • L).Good ∧ (g • L).unit = g • L.unit := good (by simp [h.1]) (h.2.smul g)
theorem Good.lies (h : L.Good) : Lies L.sites L.unit := (lies_val _).1 (h.1 ▸ L.lies)

theorem Good.mul (h : L.Good) (k : E.Good) (d : Disjoint L.sites E.sites) : (L * E).Good ∧ (L * E).unit = L.unit * E.unit :=
  good (by simp [d, h.1, k.1]) (h.2.mul k.2 (h.lies.apart k.lies d))

theorem exists_good {w S} (h : IsLine q w) (l : Lies S q) : ∃ L : Line A, L.Good ∧ L.unit = q ∧ L.width = w ∧ L.sites ⊆ S :=
  have ⟨U, s, c, l⟩ := l.exists_countable; ⟨⟨U, w, q, c, by simpa⟩, and_assoc.1 ⟨good rfl h, rfl, s⟩⟩

variable (L E) in
def Hom : AddSubgroup A where
  carrier := {x | x ∈ ratio L.unit E.unit ⊓ form (E.width - L.width) ∧ (x ≠ 0 → L.Good ∧ E.Good)}
  zero_mem' := by simp
  add_mem' {x y} h k := ⟨add_mem h.1 k.1, fun n => by by_cases e : x = 0; exacts [k.2 (by simpa [e] using n), h.2 e]⟩
  neg_mem' h := by simpa using h

theorem one_mem : 1 ∈ Hom L L ↔ L.Good := ⟨fun h => (h.2 fun e => by
  simpa [show (1 : Matrix Unit Unit A) = 0 by ext; simpa] using (ℓ (A := A)).unit 1).1, fun h => ⟨⟨one_ratio, one_form⟩, fun _ => ⟨h, h⟩⟩⟩

theorem mem_hom {x} (h : L.Good) (k : x ∈ sec L.unit L.width) : x ∈ Hom 1 L := ⟨by simpa using! k, fun _ => ⟨.one, h⟩⟩

end Line
open Line

variable (A) [Spanning A] [NeZero m]

abbrev placed : Placed (Fin 2) where
  R := A
  Line := Line A
  sites := Line.sites
  width := Line.width
  Hom := Line.Hom
  commute h k d := Sited.commute (h.lies.apart k.lies d)
  supports L := ⟨L.countable, fun _ h => Line.ext ((Set.image_congr h).trans (Set.image_id _)) rfl (L.lies.fixed h)⟩
  sites_smul _ _ := rfl
  width_mul _ _ := rfl
  width_smul _ _ := rfl
  one_mem := Line.one_mem.2 .one
  comp_mem h k := ⟨⟨mul_ratio h.1.1 k.1.1, mul_form h.1.2 k.1.2⟩, fun n => ⟨(k.2 (right_ne_zero_of_mul n)).1, (h.2 (left_ne_zero_of_mul n)).2⟩⟩
  smul_mem {L E f} g h := by
    obtain rfl | n := eq_or_ne f 0; simp
    have i := (h.2 n).1.smul g; have j := (h.2 n).2.smul g
    exact ⟨⟨i.2 ▸ j.2 ▸ smul_ratio g h.1.1, smul_form g h.1.2⟩, fun _ => ⟨i.1, j.1⟩⟩
  tensor_mem {L L' E E' f g U V} h k u v d := by
    obtain rfl | p := eq_or_ne f 0; simp
    obtain rfl | q := eq_or_ne g 0; simp
    have p := h.2 p; have q := k.2 q
    have i := p.1.mul q.1 (d.mono (by grind) (by grind)); have j := p.2.mul q.2 (d.mono (by grind) (by grind))
    refine ⟨⟨i.2 ▸ j.2 ▸ tensor_ratio h.1.1 k.1.1 (Lies.apart ?_ ?_ d), mul_form h.1.2 k.1.2 (by simp only [Line.mul_def]; widths)⟩, fun _ => ⟨i.1, j.1⟩⟩ <;> simp only [lies_prod]
    exacts [⟨u.lies.mono (by grind), p.1.lies.mono (by grind), p.2.lies.mono (by grind)⟩, ⟨v.lies.mono (by grind), q.1.lies.mono (by grind), q.2.lies.mono (by grind)⟩]
  exists_line w := have ⟨_, _, h⟩ := exists_line A w (0 : A); (exists_good h (Nominal.lies _)).imp fun _ h => ⟨Line.one_mem.2 h.1, h.2.2.1⟩
  exists_iso h k e := by
    rw [Line.one_mem] at h k
    obtain ⟨f, p, g, q, i, j⟩ := h.2.iso (e ▸ k.2)
    exact ⟨f, ⟨by rwa [e, sub_self], fun _ => ⟨h, k⟩⟩, g, ⟨⟨inv_ratio p.1 i, by simpa [e]⟩, fun _ => ⟨k, h⟩⟩, j, i⟩

def length : Length (placed A).bundles := ℓ.placed len_smul (placed A) (.id A) (fun _ _ => rfl) (·.1.2)

variable {A} in
theorem exists_series {w : ℕ → A} {u} (h : ∀ n, w n ∈ form u) (V : ℕ → Set Site) (q e : (R A)ˣ) :
    ∃ x ∈ form u, ((∀ n, w n ∈ ratio q e) → x ∈ ratio q e) ∧ ∀ k, (∀ n ≠ k, Lies (V k) (w n)) → Lies (V k) (x - w k) := by
  have f ε (p : ε > 0) := Lim.wide (sum_mem (t := range ⌈ε⁻¹⌉₊) fun n _ => h n) p
  refine (lim (A := A)).eventually_const.1 ?_
  filter_upwards [Lim.form f, eventually_imp_distrib_left.2 fun h : ∀ n, w n ∈ ratio q e => Lim.ratio f fun _ _ => sum_mem fun n _ => h n, Lim.unit_const q, Lim.unit_const e,
    eventually_countable_forall.2 fun k => eventually_imp_distrib_left.2 fun l : ∀ n ≠ k, Lies (V k) (w n) => Lim.lies (S := V k) f (w k) <|
      ((tendsto_nat_ceil_atTop.comp tendsto_inv_nhdsGT_zero).eventually_gt_atTop k).mono fun _ p => by
        dsimp at p; rw [← sum_erase_eq_sub (mem_range.2 p)]; exact (sited A _).sum_mem fun n h => l n (ne_of_mem_erase h)] with Λ a b c d e
  exact ⟨_, a.1, fun h => c ▸ d ▸ b h, e⟩

theorem isRich_commonPerfectVariety : (placed A).Rich where
  units I := (Constants.units (A := A) I).imp fun _ ⟨h, u⟩ => ⟨fun _ _ => mem_hom .one (by simpa using ⟨const_ratio (h ..), const_form (h ..)⟩), u.1, u.2⟩
  sum {L E} w V h := by
    classical
    by_cases g : L.Good ∧ E.Good; swap
    · exact ⟨0, zero_mem _, fun k _ => .of_fixed (by simp [not_imp_comm.1 (h k).2 g])⟩
    obtain ⟨x, f, r, l⟩ := exists_series (h · |>.1.2) V L.unit E.unit
    exact ⟨x, ⟨⟨r (h · |>.1.1), f⟩, fun _ => g⟩, l⟩
  factor {L f t} h g p l := by
    obtain ⟨q, -, hq⟩ := exists_fresh A (w := L.width - dg t) (sub_nonneg.2 l) f
    obtain ⟨ι, _, y, hy, onto⟩ := hq.2 (v := dg t) fun _ => p
    obtain ⟨S, c, on⟩ := exists_lies (q, y)
    obtain ⟨e, off, he⟩ := exists_dense A (w := dg t) (by widths) c
    rw [lies_prod] at on
    obtain ⟨u, hu, v, -, -, inv⟩ := (add_sub_cancel _ L.width ▸ he.mul hq ⟨S, on.1, off⟩).isLine.iso (Line.one_mem.1 g).2
    let Y i := u * y ((Fintype.equivFin ι).symm i)
    have mem i : Y i ∈ ratio e L.unit ⊓ form (L.width - dg t) := ⟨mul_ratio hu.1 (by simpa using twist_ratio (hy _).1 (on.2.apply _) off), mul_form hu.2 (hy _).2⟩
    grw [ℓ.row_le (x := Y) (y := y) (w' := dg t) (s := 0) v (fun i j => if i = Fintype.equivFin ι j then 1 else 0) (fun _ _ => by split <;> simp [Filtered.one_mem])
      (by simp [Y, ← mul_assoc, inv])] at onto
    obtain ⟨z, hz, eq⟩ := exists_solution (by simpa using h.1.1) (mem · |>.1) .one (v := dg t) (by simpa using he.isLine) fun s z => by
      obtain ⟨M, later⟩ := exists_row_nearly_surjective A (v := L.width) (u := dg s) (p.trans_le <| l ·) (by widths)
      grw [← later (mem · |>.2) (by widths), ← onto, ℓ.le_target (u := fun _ => L.width + dg s) fun _ j => by
        cases j; exacts [widen h.1.2 (by simp), widen (mem _).2]]
      simp
    obtain ⟨E, k, rfl, w, -⟩ := exists_good he.isLine off
    exact ⟨E, Line.one_mem.2 k, w, _, Y, z, fun i => ⟨⟨w ▸ mem i, fun _ => ⟨k, Line.one_mem.1 g⟩⟩, mem_hom k (w ▸ hz i)⟩, eq.symm⟩

theorem full : (length A).Full := by
  classical
  intro F G f h ε z
  obtain ⟨δ, p, l⟩ := (small (f := fun t => ℓ.null (F.line · |>.width) f + t) (g := fun t => ℓ.null (fun j => (F.line j).width - dg t) f + ε) (by simpa)).pos
  obtain ⟨L, one, w⟩ := (placed A).exists_line (dg δ)
  refine ⟨⟨L, one⟩, exists_and_left.2 ⟨w.ge.trans' fun _ => p.le, ?_⟩⟩
  by_cases d : ∀ i, F.deg i = 0; swap
  · exact ⟨0, 0, zero_mem _, Matrix.mul_zero _, (absurd · d)⟩
  obtain ⟨ι, _, s, hs, kills, n⟩ := exists_kernel (A := A) (r := f) (h · · |>.1.1.1) (fun j => (Line.one_mem.1 (F.one_mem j)).2) (Line.one_mem.1 one).2 p
  refine ⟨_, s.submatrix id (Fintype.equivFin ι).symm,
    fun j _ => ⟨⟨hs .., fun _ => ⟨Line.one_mem.1 one, Line.one_mem.1 (F.one_mem j)⟩⟩, fun _ => d j⟩, Matrix.ext fun i _ => congrFun₂ kills i _, fun _ => ?_⟩
  grw [ℓ.sub (f := s.submatrix id (Fintype.equivFin ι).symm) (g := s) (v := fun _ => dg δ) id (Fintype.equivFin ι) (by simp)] at n
  dsimp only at w; simp only [length, Len.placed_len, RingHom.coe_id, Matrix.map_id, Len.one, w, Len.null] at l n ⊢; linarith

end SteinbergForms.Canonical.Forms
