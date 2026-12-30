import Gln.GaussianModel.SteinbergForms.Canonical.Forms.RegularSequences
import Gln.GaussianModel.SteinbergForms.Canonical.Langton.NullityGauge

noncomputable section
namespace SteinbergForms.Canonical.Forms
open CategoryTheory Matrix Finset Filter GaussianFoundations GaussianFoundations.Laurent Round Move Cx Theory

set_option linter.unusedSectionVars false

theorem _root_.SteinbergForms.Round.Theory.Extends.acyclic {σ : Type} {𝔅 : Bundles σ} {K H : Theory 𝔅} {n} (e : K.Extends H n) {Y : Cx 𝔅} (t : ℝ)
    (h : ∀ j w, (∀ s, t ≤ w s) → (K.twist j w).h Y ≤ 0) : K.Acyclic Y := fun j w => by
  obtain ⟨G, -, -, v, -, b, -, -, a⟩ := e.early ⟨𝟙 (free (𝔅.O w) Unit (-j))⟩ (-t)
  have cell {K : Theory 𝔅} {Y j w} : ((K.tensor Y).twist j w).h 𝔅.unit = (K.twist j w).h Y := by rw [← twist_tensor, Theory.h_tensor, tensor_unit]
  have : (K.tensor Y).Acyclic (cone v) := fun j w => by
    rw [← twist_tensor, Theory.h_tensor]; exact h_le_cells _ fun _ => cell.trans_le (a.twist _ _ _ _)
  rw [Theory.twist, Theory.h_tensor, Theory.h, ← this.ρ.1]
  exact (le_target ..).trans (h_le_cells _ fun i => cell.trans_le (h _ _ (by simpa using b i)))

theorem _root_.SteinbergForms.Round.Cx.width_twist {σ : Type} {𝔅 : Bundles σ} {F : Cx 𝔅} {w j} (i) : 𝔅.width ((F ⊠ free (𝔅.O w) Unit j).line i) = 𝔅.width (F.line i.1) + w := by simp

theorem _root_.SteinbergForms.Round.Cx.mat_twist {σ : Type} {𝔅 : Bundles σ} {F G : Cx 𝔅} {L n} (f : F ⟶ G) (i j) : mat (f ⊡ 𝟙 (free L Unit n)) i j = left • mat f i.1 j.1 := by simp

theorem _root_.SteinbergForms.Round.Cx.born_twist {σ : Type} {𝔅 : Bundles σ} {F : Cx 𝔅} {w j} (h : ∀ i, 0 ≤ 𝔅.width (F.line i) + w) : (F ⊠ free (𝔅.O w) Unit j).Born 0 :=
  fun i s => by simpa using h i.1 s

def Plain := Multiplicative Width
deriving CommMonoid

def Plain.width : Plain ≃ Width := .refl _

instance : MulDistribMulAction Laurent.Sym Plain := .compHom _ (1 : _ →* MulAut Plain)

variable {m : ℕ} [NeZero m] (A B : Type) [Ring A] [Sited A] [Filtered A] [Space A m] [Constants A] [Common A] [Spanning A] [Ring B] [Sited B] [Filtered B] [Space B m]

abbrev plain : Placed (Fin 2) where
  R := B
  Line := Plain
  sites _ := ∅
  width := Plain.width
  Hom L E := form (E.width - L.width)
  commute h k d := Sited.commute (h.lies.apart k.lies d)
  supports _ := ⟨by simp, fun _ _ => rfl⟩
  sites_smul := by simp
  width_mul _ _ := rfl
  width_smul _ _ := rfl
  one_mem := one_form
  comp_mem h k := mul_form h k
  smul_mem g h := smul_form g h
  tensor_mem h k _ _ _ := mul_form h k (sub_add_sub_comm ..).le
  exists_line w := ⟨w, one_form, rfl⟩
  exists_iso _ _ e := ⟨1, one_form (by simp [e]), 1, one_form (by simp [e]), by simp⟩

def plainLength : Length (plain B).bundles := ℓ.placed len_smul (plain B) (.id B) (fun _ _ => rfl) id

variable {B} in
theorem plain_ρ {F G : Cx (plain B).bundles} (f : F ⟶ G) (a : ∀ i, F.deg i = 0) (b : ∀ i, G.deg i = 0) : (plainLength B).theory.ρ f = ℓ.len (Plain.width <| F.line ·) (mat f) := by
  have z {F : Cx (plain B).bundles} (a : ∀ i, F.deg i = 0) : F.d = 0 := Matrix.ext fun i j => by_contra fun n => by simpa [a] using (F.d_mem i j).2 n
  have e : (plainLength B).bounds (fib f) = ℓ.len (Plain.width <| F.line ·) (mat f) := le_antisymm
    (ℓ.le (of fun i k => if i = .inl k then 1 else 0) (of fun k j => if j = .inr k then 1 else 0) (fun _ _ => by dsimp only [of_apply]; split; exacts [one_form (by simp [*]), zero_mem _])
      (by ext (i | i) (j | j) <;> simp [mul_apply, Cx.proj, diagonal_apply, z a, z b, a, b]))
    (ℓ.le (of fun k i => if i = .inl k then 1 else 0) _ (.sub (e := .inr) fun _ => le_rfl) (by ext; simp [mul_apply, one_apply, Cx.proj, diagonal_apply, a]))
  refine Eq.trans ?_ e
  change Length.ρ _ _ = _; simp [Length.ρ, Length.bounds, z a, z b, Length.len_zero]

structure Factor where
  π : A →+* B
  σ : B → A
  ker {x s} : π x * s = 0 → x * σ s = 0
  π_σ (x) : π (σ x) = x
  π_smul (g : Laurent.Sym) (x) : π (g • x) = g • π x
  σ_smul (g : Laurent.Sym) (x) : σ (g • x) = g • σ x
  π_mem {w x} : x ∈ form w → π x ∈ form w
  σ_mem {w x} : x ∈ form w → σ x ∈ form w
  fair {a b : Type} [Fintype a] [Fintype b] {r : Matrix a b A} {Q : a → (R A)ˣ} {q : b → (R A)ˣ} {w : b → Width} : (∀ i j, r i j ∈ ratio (q j) (Q i)) →
    (∀ j, IsLine (q j) (w j)) → ℓ.len w (r.map π) = ℓ.len w r

theorem base : (length A).theory.Base (2 * m + 1) := (regular A).base (isRich_commonPerfectVariety A) (full A)

def theory : Theory (placed A).bundles := (base A).exists_extends.choose

theorem theory_extends : (theory A).Extends (length A).theory (2 * m + 1) := (base A).exists_extends.choose_spec

instance : (placed A).bundles.Perfect := (isRich_commonPerfectVariety A).perfect

namespace Factor
variable {A B} (P : Factor A B)
include P

protected theorem isRich_formComplexes : (plain B).Rich where
  units I := have ⟨e, h, u⟩ := Constants.units (A := A) I
    ⟨(P.π <| e · ·), fun _ _ => widen (P.π_mem (const_form (h ..))), by simp [← map_mul, u.mul, apply_ite P.π], by simp [← map_sum, u.sum]⟩
  sum {L E} w V h := (exists_series (P.σ_mem <| h ·) V 1 1).elim fun x ⟨k, _, l⟩ => ⟨_, P.π_mem k, fun n o =>
    (l n fun i e => (o i e).of fun _ e => by rw [← P.σ_smul, e]).of fun _ e => by simpa [P.π_smul, P.π_σ] using congr(P.π $e)⟩
  factor {L f t} h _ p l := by
    obtain ⟨q, -, d⟩ := exists_dense A (w := L.width - dg t) (sub_nonneg.2 l) Set.countable_empty
    obtain ⟨ι, _, y, hy, k⟩ := d.exists_sum (v := dg t) fun _ => p
    obtain ⟨z, hz, e⟩ := k _ (widen (P.σ_mem h) (by simp [show Plain.width 1 = 0 from rfl]))
    let n := (Fintype.equivFin ι).symm
    exact ⟨dg t, one_form, rfl, _, _, _, fun i => ⟨P.π_mem (hy (n i)).2, widen (P.π_mem (hz (n i))) (sub_zero _).ge⟩,
      (n.sum_comp fun i => P.π (y i) * P.π (z i)).trans (by simpa [dotProduct, P.π_σ] using congr(P.π $e).symm)⟩

protected theorem regular : Placed.Regular (plainLength B) (vol m) (2 * m + 1) where
  volume _ _ := ℓ.unit _
  degree := (regular A).degree
  out {k} w nef := by
    obtain ⟨L, x, h, d, l⟩ := exists_regular w nef Set.countable_empty (fun _ : Unit => (Space.toric (A := A)).chain.choose_spec.1) (fun _ => finZeroElim) (by simp)
    refine ⟨(Plain.width.symm <| w ·), (L · |>.sites), (P.π <| x ·), fun i => ⟨one_form, rfl, by simp, ⟨(L i).countable, fun _ e => by rw [← P.π_smul, (h i).2.2.2.1.fixed e]⟩,
      widen (P.π_mem (h i).2.2.2.2.2) (sub_zero _).ge⟩, d, fun E _ p _ => ?_⟩
    obtain ⟨q, off, dense⟩ := exists_dense A p (Set.countable_iUnion fun i => (L i).countable)
    obtain ⟨N, good, -, width, off⟩ := Line.exists_good dense.isLine off
    have prod (s : Finset (Fin k)) : (N * ∏ j ∈ s, L j).Good ∧ (N * ∏ j ∈ s, L j).width = E.width + ∑ j ∈ s, w j ∧ ∀ i ∉ s, Disjoint (N * ∏ j ∈ s, L j).sites (L i).sites := by
      induction s using Finset.cons_induction with
      | empty => simpa [-Set.compl_iUnion, good, width, Set.subset_compl_iff_disjoint_right] using off
      | cons i s n k =>
        rw [prod_cons, mul_comm (L i), ← mul_assoc]
        exact ⟨(k.1.mul (h i).1 (k.2.2 i n)).1, by rw [(Line.mul_def ..).2.1, k.2.1, (h i).2.1, sum_cons]; abel,
          fun j m => Set.disjoint_union_left.2 ⟨k.2.2 j (by grind), d (by grind)⟩⟩
    have fair := P.fair (r := of fun _ : Unit => x) (Q := fun _ => (N * ∏ j, L j).unit) (fun _ i => by
      have k := prod (univ.erase i)
      rw [← prod_erase_mul _ _ (mem_univ i), ← mul_assoc, (k.1.mul (h i).1 (k.2.2 i (by simp))).2]
      simpa only [mul_one] using! twist_ratio (h i).2.2.2.2.1 (h i).2.2.2.1 (k.1.lies.mono (k.2.2 i (by simp)).subset_compl_right)) fun i => (prod (univ.erase i)).1.2
    simp only [(prod _).2.1] at fair
    convert l () (E.width + ∑ i, w i) (by simpa using p) using 1
    · exact congrArg (_ - ·) (fair.trans (ℓ.reindex (.refl _) (Equiv.sumEmpty ..).symm (fun _ _ => rfl) (by simp [add_sub_assoc])))
    · rw [List.ofFn_zero, List.append_nil, ← List.sum_ofFn, drop_eq, List.ofFn_eq_map, difference_eq _ _ (List.nodup_finRange k)]; simp [compl_eq_univ_sdiff]

theorem koszul : (plainLength B).theory.HasKoszul (2 * m + 1) := ⟨fun t w _ l =>
  have ⟨y, h⟩ := P.regular.acyclic P.isRich_formComplexes (fun b => bif b then w else fun s => t - w s) (by rintro (_ | _) s; exacts [sub_nonneg.2 (l s).2, (l s).1])
  Theory.exists_product l y h⟩

def theory : Theory (plain B).bundles := P.koszul.exists_extends.choose

theorem theory_extends : P.theory.Extends (plainLength B).theory (2 * m + 1) := P.koszul.exists_extends.choose_spec

abbrev embedding : Langton.Embedding (placed A).bundles (plain B).bundles where
  φ := P.π
  line := ⟨⟨(Plain.width.symm ·.width), rfl⟩, fun _ _ => rfl⟩
  map_smul g x := have ⟨_, i, j⟩ := ((g.eventually_act (α := A) x).and (g.eventually_act (P.π x))).exists; (congrArg P.π i).trans ((P.π_smul ..).trans j.symm)
  line_smul g L := ((placed A).bundles.width_smul g L).trans ((plain B).bundles.width_smul g _).symm
  width _ := rfl
  mem h := P.π_mem h.1.2

variable {F G : Cx (placed A).bundles}

theorem length_ρ (f : F ⟶ G) : (plainLength B).theory.ρ (P.embedding.map f) = (length A).theory.ρ f := by
  have e F : (plainLength B).bounds (P.embedding.obj F) = (length A).bounds F :=
    .trans (congrArg (ℓ.len _) (by ext; simp [Cx.proj, apply_ite P.π])) <|
      P.fair (r := F.d * F.proj 0) (mul_maps F.d_maps (F.proj_maps 0) rfl · · |>.1.1.1) fun j => (Line.one_mem.1 (F.one_mem j)).2
  change Length.ρ _ _ = Length.ρ _ _
  simp only [Length.ρ, ← e]; congr 2
  · exact ℓ.reindex (.refl _) (.refl _) (by rintro (i | i) (j | j) <;> simp [Cx.proj]) (by rintro (_ | _) <;> rfl)
  · exact congrArg (ℓ.len _) (by ext; simp [Cx.proj, neg_ite])

theorem ρ_eq (f : F ⟶ G) : P.theory.ρ (P.embedding.map f) = (Forms.theory A).ρ f := by
  have born {F G : Cx (placed A).bundles} (f : F ⟶ G) (a : F.Born 0) (b : G.Born 0) :=
    (P.theory_extends.eq (P.embedding.map f) a b).trans ((P.length_ρ f).trans ((Forms.theory_extends A).eq f a b).symm)
  have acyclic {F G : Cx (placed A).bundles} {v : F ⟶ G} (h : (Forms.theory A).Acyclic (cone v)) : P.theory.Acyclic (cone (P.embedding.map v)) := by
    obtain ⟨t, b⟩ := ((cone v).eventually_born 0).exists
    refine P.theory_extends.acyclic t fun j w l => ?_
    have b : (cone v ⊠ free (Bundles.O _ w) Unit (-j)).Born 0 := Cx.born_twist fun i s => by have := b i s; have := l s; rw [Pi.add_apply, Pi.zero_apply]; linarith
    refine le_of_eq_of_le (.trans ?_ (born (𝟙 _ ⊡ 𝟙 _) b b)) (h j w)
    rw [← h_like _ (P.embedding.coneLike v), ← P.embedding.ρ_tensor, P.embedding.map_id, P.embedding.map_id, ← tensor_ρ,
      tensor_pure (w := w) (n := -j) _ ⟨fun _ => width_O (𝔅 := (placed A).bundles) w, by simp⟩]; simp
  obtain ⟨_, q, u, v, a, b, e, x, y⟩ := (Forms.theory_extends A).early ⟨f⟩ 0
  rw [← y.ρ.1, ← e, x.ρ.2, ← born _ a b, ← (acyclic y).ρ.1, ← (acyclic x).ρ.2 (P.embedding.map q.b)]
  congr 1; ext1; simp only [mat_comp, Langton.Embedding.mat_map, ← Matrix.map_mul]; exact congr((mat $e).map P.π).symm

theorem len_eq {a b : Type} [Fintype a] [Fintype b] {r : Matrix a b A} {Q q u} (k : ∀ i j, r i j ∈ ratio q Q) (h : IsLine q u) (v) :
    ℓ.len (fun _ => v) (r.map P.π) = ℓ.len (fun _ => v) r := by
  obtain ⟨S, c, on⟩ := exists_lies (r, q)
  obtain ⟨e, off, l⟩ := exists_line_off A (v - u) c
  rw [lies_prod] at on
  exact P.fair (fun i j => twist_ratio (k i j) ((on.1.apply i).apply j) off) fun _ => by simpa using l.mul h (off.apart on.2 disjoint_compl_left)

theorem vanishes {F : Cx (plain B).bundles} {j w} (a : ∀ i, F.deg i ≠ j) (b : ∀ i, 0 ≤ Plain.width (F.line i) + w) : (P.theory.twist j w).h F ≤ 0 := by
  have b : (F ⊠ free (Bundles.O _ w) Unit (-j)).Born 0 := Cx.born_twist b
  have z : (F ⊠ free (Bundles.O _ w) Unit (-j)).proj 0 = 0 := by simp [Cx.proj, add_neg_eq_zero, a]
  grw [h_twist, Theory.h, P.theory_extends.eq _ b b, ← Theory.h, Length.h_eq, ← Length.len_nonneg _ (mul_maps (Cx.d_maps _) (Cx.proj_maps _ (-1)) rfl), z]; simp

theorem twist_ρ {F G : Cx (plain B).bundles} (f : F ⟶ G) {w} (a : ∀ i, F.deg i = 0 ∧ 0 ≤ Plain.width (F.line i) + w) (b : ∀ i, G.deg i = 0 ∧ 0 ≤ Plain.width (G.line i) + w) :
    (P.theory.twist 0 w).ρ f = ℓ.len (fun i => Plain.width (F.line i) + w) (mat f) := by
  obtain ⟨g, e⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => left.eventually_act (α := B) (mat f i j)).exists
  rw [Theory.twist, tensor_ρ, P.theory_extends.eq _ (Cx.born_twist (a · |>.2)) (Cx.born_twist (b · |>.2)), plain_ρ _ (by simp [a]) (by simp [b]), ← len_smul g _ (mat f)]
  exact ℓ.reindex (.prodPUnit _) (.prodPUnit _) (fun i j => (e i.1 j.1).symm.trans (Cx.mat_twist f i j).symm) fun j => Cx.width_twist j

end Factor
end SteinbergForms.Canonical.Forms
