import Gln.GaussianModel.SteinbergForms.Cycles.BundleApproximation.Cone
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism

noncomputable section
namespace SteinbergForms.Cycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι n n' : Type} [MulAction G P] [Fintype ι] [Finite n] [Finite n']
  {S : Variety Ω G P} {F : S.Ground} {U V : Set Site} {T : Stop Ω G P ι} {l : List (Stop Ω G P ι)} {v : ℝ}
set_option linter.unusedSectionVars false

def test (T : Stop Ω G P ι) (l : List (Stop Ω G P ι)) : Ω.Sub Unit := (edges T l).foldr (· ⊓ ·) ⊤
@[simp] theorem test_nil : test T [] = ⊤ := rfl
theorem test_cons {T'} : test T (T' :: l) = T.edgeDiagonal T'.toTuple id 1 ⊓ test T' l := rfl

theorem on_test (T : Stop Ω G P ι) : ∀ l, On (T.sites ∪ sitesOf l) (test T l)
  | [] => Class.top _
  | T' :: l => Class.inf _ (on_edges List.mem_cons_self) (On.inr (on_test T' l))

theorem test_le (T : Stop Ω G P ι) : ∀ l, test T l ≤ spaces l
  | [] => le_rfl
  | T' :: l => inf_le_inf ((T.diagonalSum_le_inf ..).trans inf_le_right) (test_le T' l)

namespace Term
variable {Y : Term Ω G P ι n}

def AllFlat (Y : Term Ω G P ι n) (F : S.Ground) (U : Set Site) : Prop := ∀ v l, IsPath F v U l → Y.Flat l

theorem AllFlat.mono (h : Y.AllFlat F U) (s : U ⊆ V) : Y.AllFlat F V := fun v l p => h v l (p.anti s)

theorem _root_.SteinbergForms.Cycle.IsPath.cons {v'} (p : IsPath F v' (U ∪ T.sites) l) (t : T.IsSlim F v) (d : Disjoint U T.sites) : IsPath F (max v v') U (T :: l) :=
  ⟨t.mono (le_max_left ..), d, p.mono (le_max_right ..)⟩

theorem AllFlat.hang (h : Y.AllFlat F U) (y : Y.Valid F U) (t : T.IsSlim F v) (d : Disjoint U T.sites) : (Y.hang T).AllFlat F (U ∪ T.sites) :=
  fun _ _ p => y.flat_hang (p.cons t d) (Class.top _) (h _ _ (p.cons t d))

theorem Flat.passes (f : Y.Flat (T :: l)) (y : Y.Valid F U) (p : IsPath F v U (T :: l)) :
    (Y.hang T).rel ⊓ (test T l).pow n ≤ Y.rel ⊔ Y.top ⊓ (test Y.toStop (T :: l)).pow n := by
  obtain ⟨L, s, d⟩ := f
  simp only [Set.insert_subset_iff, Set.image_subset_iff, inf_top_eq, spaces_cons] at s
  set Z := Y.top ⊓ (T.space ⊓ spaces l).pow n with hZ
  have key (es : List (Ω.Sub Unit)) (m : ∀ D ∈ es, Z ⊓ D.pow n ∈ L) {a b} (x : a ∈ L) (z : b ∈ L) (k : a ⊔ b ≤ Z) :
      (a ⊔ b) ⊓ (es.foldr (· ⊓ ·) ⊤).pow n ≤ a ⊔ b ⊓ (es.foldr (· ⊓ ·) ⊤).pow n := by
    induction es generalizing a b with
    | nil => simp
    | cons D es i =>
      rw [List.forall_mem_cons] at m
      rw [List.foldr_cons, pow_inf', ← inf_assoc, ← inf_eq_left.2 k, inf_assoc _ Z, inf_comm (a ⊔ b), d _ m.1 _ x _ z]
      refine (i m.2 (L.inf_mem m.1 x) (L.inf_mem m.1 z) (by simp [inf_assoc])).trans (sup_le_sup inf_le_right ?_)
      exact fun _ h => ⟨h.1.2, h.1.1.2, h.2⟩
  rw [← inf_eq_right.2 (pow_mono' (n := n) (test_le T l)), ← inf_assoc, y.hang_rel_inf (On.mono (on_spaces l) p.2.2.disjoint.subset_compl_left)]
  refine (key (edges T l) (fun D m => s.2 (by simp [m])) s.1 (s.2 (by simp)) (sup_le (inf_le_inf_right _ y.rel_le) inf_le_left)).trans (sup_le_sup inf_le_left ?_)
  rw [test_cons, pow_inf']; exact fun _ h => ⟨h.1.1.1, h.1.2, h.2⟩

end Term
namespace Complex
variable {Y : Complex Ω G P ι n} {a : ℕ} {ρ : Ω.Sub Unit}

def ExactOn (Y : Complex Ω G P ι n) (a : ℕ) (ρ : Ω.Sub Unit) : Prop := Y.cycles a ⊓ ρ.pow n ≤ Y.rel a ⊔ (Y.d a).image (Y.top (a + 1) ⊓ ρ.pow n)

theorem exactOn_top : Y.ExactOn a ⊤ ↔ Y.cycles a ≤ Y.bounds a := by simp [ExactOn, bounds]

theorem Valid.step (h : Y.Valid F U) (p : IsPath F v U (T :: l)) {X} (o : On U X) (g : Y.cycles a ≤ Y.bounds a ⊔ X)
    (e : ∀ b < a, Y.ExactOn b (test Y.toStop (T :: l))) (f : ∀ b, (Y.hang T).rel b ⊓ (test T l).pow n ≤ Y.rel b ⊔ Y.top b ⊓ (test Y.toStop (T :: l)).pow n) :
    (Y.hang T).cycles a ⊓ (test T l).pow n ≤
      (Y.hang T).rel a ⊔ (Y.d a).image ((Y.hang T).top (a + 1) ⊓ (test T l).pow n) ⊔ X ⊓ (T.space ⊓ test T l).pow n := by
  have d := p.disjoint; have t := on_test T l; rw [sitesOf_cons] at d
  have od (a) : On U (Y.d a).graph := On.mono (h.on_d a) Set.sdiff_subset
  have ot (a) : On U (Y.top a) := (h.term a).on_top
  have i {k} [Finite k] {Z : Ω.Sub k} (z : On U Z) : Indep Z (T.space ⊓ test T l) := On.indep z (Class.inf _ (On.inl T.on_space) t) d
  suffices (Y.hang T).cycles a ⊓ (test T l).pow n ≤ (Y.hang T).rel a ⊔ Y.cycles a ⊓ (T.space ⊓ test T l).pow n by
    have r : On U (Y.rel a) := (h.term a).on_rel
    have b := Class.HasMap.image (od a) (ot (a + 1))
    grw [this, g]
    rw [bounds, sup_inf_pow (i (Class.sup _ r b)) (i o), sup_inf_pow (i r) (i b), ← image_inf_pow (i (od a)) (i (ot _)), ← sup_assoc, ← sup_assoc]
    gcongr ?_ ⊔ (Y.d a).image ?_ ⊔ _
    exacts [sup_le le_rfl (le_sup_of_le_left (inf_le_inf_left _ (pow_mono' inf_le_left))), by rw [hang_top, pow_inf', inf_assoc]]
  rw [pow_inf']
  obtain _ | a := a
  · exact le_sup_of_le_right (inf_assoc ..).le
  rintro y ⟨m, r⟩
  obtain ⟨m, c⟩ := mem_cycles.1 m
  obtain ⟨u, k, z, s, q⟩ := mem_sup.1 (f a ⟨c, apply_mem_pow (On.indep (od a) t d) r⟩)
  obtain rfl : z = Y.d a y - u := eq_sub_of_add_eq' q
  obtain ⟨x, j, w⟩ := mem_sup_image.1 <| e a a.lt_add_one (x := Y.d a y - u) ⟨by
    obtain _ | a := a
    exacts [s.1, mem_cycles.2 ⟨s.1, by simpa using sub_mem (apply_mem (h.square a) (apply_mem le_rfl m.1)) (apply_mem (h.rel a) k)⟩], s.2⟩
  rw [test_cons, pow_inf'] at j
  exact mem_sup.2 ⟨x, le_sup_right (a := Y.rel (a + 1) ⊓ _) ⟨j.1, j.2.1⟩, y - x, mem_inf.2 ⟨mem_cycles.2 ⟨sub_mem m.1 j.1, by convert add_mem w k using 1; simp; abel⟩,
    sub_mem ⟨m.2, r⟩ ⟨pow_mono' ((Y.diagonalSum_le_inf ..).trans inf_le_right) j.2.1, j.2.2⟩⟩, by simp⟩

theorem cone_passes {A : Complex Ω G P ι n'} {f} (e : A.toStop = Y.toStop) (y : Y.Valid F U) (z : A.Valid F U) (h : ∀ a, (Y.term a).AllFlat F U)
    (k : ∀ a, (A.term a).AllFlat F U) (p : IsPath F v U (T :: l)) (b) : ((Y.cone A f).hang T).rel b ⊓ (test T l).pow _ ≤
      (Y.cone A f).rel b ⊔ (Y.cone A f).top b ⊓ (test Y.toStop (T :: l)).pow _ := by
  simp only [cone_hang e, cone_rel, cone_top e, prod_inf_pow, prod_sup_prod', prod_le_prod]
  exact ⟨(h b _ _ p).passes (y.term b) p, e ▸ (k _ _ _ p).passes (z.term _) p⟩

end Complex

theorem exists_generators {Z B : Ω.Sub n} {A : Set Site} (z : F.const Z) (b : F.const B) (oz : On U Z) (ob : On U B) (r : exc Z B ≤ 1) (u : U.Countable)
    (a : A.Countable) (d : Disjoint U A) : ∃ (Q : Ω.Sub Unit) (e : Ω.Map Unit n) (V : Set Site), V.Countable ∧ U ⊆ V ∧ Disjoint V A ∧ F.const Q ∧
      F.const e.graph ∧ On V Q ∧ On V e.graph ∧ rk Q = exc Z B ∧ e.image Q ≤ Z ∧ Z ≤ B ⊔ e.image Q := by
  obtain ⟨X, x, l, -, s, k⟩ := F.rich.exists_compl_in (le_baseConstantPart b) z
  obtain ⟨E, c, -, -, t⟩ := F.rich.exists_between (N' := (⊥ : Ω.Sub Unit)) (t := 1 - rk X) (Class.bot _) F.const.top bot_le (by simpa [k]) (by simp)
  obtain ⟨e, m, rfl, rfl⟩ := F.rich.exists_map c x (by simp [t])
  obtain ⟨Q, q, h⟩ := F.rich.exists_isCompl (le_baseConstantPart c)
  have i : e.image Q = e.range := by rw [Lin.Map.range, ← h.sup_eq_top, e.image_sup, e.image_preimage]; simp
  obtain ⟨g, V, f, v, -, n, o⟩ := exists_perm_fresh u a (Q.prod e.graph)
  have j : ((perm g : Emb Ω Ω).onMap e).image (perm g Q) = perm g e.range := by simp [← i]
  refine ⟨perm g Q, (perm g : Emb Ω Ω).onMap e, U ∪ V, u.union v, Set.subset_union_left, d.union_left n.symm, F.const.perm_mem g q,
    by simpa using F.const.perm_mem g m, by simpa using Class.map _ (f := .fst) o, by simpa using Class.map _ (f := .snd) o, ?_, ?_, ?_⟩
  · rw [← k, ← i, e.rk_image, excess_eq_rank_sub_rank_inf₂, h.symm.inf_eq_bot]; simp [rk_bot]
  · rw [j, ← On.fixed oz f]; exact (perm g : Emb Ω Ω).mono l
  · rw [j, ← On.fixed oz f, ← On.fixed ob f, ← Hom.map_sup]; exact (perm g : Emb Ω Ω).mono (s.ge.trans (sup_le_sup_right inf_le_left _))

end SteinbergForms.Cycle
