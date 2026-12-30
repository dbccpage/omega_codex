import Gln.GaussianModel.SteinbergForms.Cycles.PathPairs
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.Defs
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundleForms
import Gln.GaussianModel.SteinbergForms.Cycles.Ultrapowers
import Gln.GaussianModel.SteinbergForms.Cycles.DistributiveDiagonals

noncomputable section
namespace SteinbergForms.Cycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι κ n n' : Type} [MulAction G P] [Fintype ι] [Fintype κ] [Finite n] [Finite n']
  {S : Variety Ω G P} {F : S.Ground} {U V : Set Site} {v : ℝ} {k : ℕ} {p l : List (Stop Ω G P ι)} {T : Stop Ω G P ι} {𝒰 : Ultrafilter ℕ}
set_option linter.unusedSectionVars false

theorem Stop.IsSlim.unit_le (s : T.IsSlim F v) : T.unit ≤ rk T.space := T.rk_space ▸ le_mul_of_one_le_right T.unit_pos.le
  (Finset.one_le_prod₀ fun i _ => G.vol_one ▸ G.vol_mono zero_le_one fun a => (s.width i a).1)

theorem IsPath.rk_spaces (q : IsPath F v U (p ++ l)) : rk (spaces (p ++ l)) = rk (spaces p) * rk (spaces l) :=
  spaces_append (l := p) ▸ (On.indep (On.inr (on_spaces p)) (on_spaces l) (isPath_append.1 q).2.disjoint).rk_inf

theorem IsPath.units_le (q : IsPath F v U l) : units l ≤ rk (spaces l) := by
  induction l generalizing U with
  | nil => simp
  | cons T l i => exact (mul_le_mul q.1.unit_le (i q.2.2) (units_pos l).le (rk_nonneg _)).trans (by simpa using (q.rk_spaces (p := [T])).ge)

variable (G ι v k) in
def pathSize : ℝ := (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one fun j => reach G ι ((j + 1) * v)

namespace Term
variable {Y : Term Ω G P ι n}

theorem OnPath.along (h : Y.OnPath F U p) (q : IsPath F v U l) : (Y.along l).OnPath F (U ∪ sitesOf l) (p ++ l) := by
  induction l generalizing Y U p with
  | nil => simpa using h
  | cons T l i => simpa [Set.union_assoc] using i (h.hang q.2.1) q.2.2

theorem OnPath.last (h : Y.OnPath F U p) : p.getLast? = Y.toStop := by
  obtain ⟨T, l, ⟨_, rfl⟩, _, -, -, rfl⟩ := h; simp [along_toStop, List.getLast?_cons]

theorem OnPath.isSlim (h : Y.OnPath F U p) (q : IsPath F v V p) : Y.IsSlim F v := (q.pairwise.1 _ (List.mem_of_getLast? h.last)).1

theorem OnPath.isGood [IsRich Ω] [S.Smooth] (h : Y.OnPath F U p) (q : IsPath F v V p) (a : p.length ≤ k) : Y.IsGood F (pathSize G ι v k) := by
  obtain ⟨T, l, ⟨_, rfl⟩, X, c, o, rfl⟩ := h
  have q := (isPath_append.1 q).2
  refine (isGood_path (Y := ⟨T, X, ⊥⟩) (U := (sitesOf l)ᶜ) ⟨q.1.mem, q.1.fits q.1, ⟨c, Class.bot _⟩, Set.subset_union_right.trans q.2.2.disjoint.subset_compl_right,
    On.mono o fun _ m => ⟨(m.2 <| .inr ·), (m.2 <| .inl ·)⟩, Class.bot _, bot_le⟩ q.1 rfl (q.2.2.off disjoint_compl_left)).mono ?_
  exact Finset.le_sup' (fun j : ℕ => reach G ι ((j + 1) * v)) (by simp at a ⊢; omega)

theorem Valid.number_move (y : Y.Valid F U) {s : Equiv.Perm Site} (f : ∀ a ∈ U, s a = a) (M : Tuple Ω G P κ) (π g) :
    Y.number (M.move s) π g = Y.number M π g := by
  have t : Y.edgeDiagonal (M.move s) π g = perm s (Y.edgeDiagonal M π g) := by
    rw [Stop.diagonalSum_eq_null, Stop.diagonalSum_eq_null, ← Sheaf.null_move, Sheaf.LiesOn.move_eq ⟨fun i => (Y.subset_sites i).trans y.sites, Class.bot _⟩ f]
  rw [number, number, ← (perm s : Emb Ω Ω).excess_hom_eq (Y.top ⊓ M.space.pow n)]
  simp [-Emb.excess_hom_eq, null, t, On.fixed y.on_top f, On.fixed y.on_rel f]

end Term

theorem Complex.exists_good_limit [IsRich Ω] [S.Smooth] (W : F.Power 𝒰) {Y : Complex Ω G P ι n} {B : ℕ → Complex Ω G P ι n'} {f : ℕ → ℕ → Ω.Map n' n}
    (u : U.Countable) (q : IsPath F v ∅ p) (a : p.length ≤ k) (y : Y.Valid F U) (b : ∀ i, (B i).Valid F U) (c : ∀ i, (Y.cone (B i) (f i)).Valid F U)
    (oy : ∀ a, (Y.term a).OnPath F U p) (ob : ∀ i a, ((B i).term a).OnPath F U p) :
    ∃ C, IsLim (fun _ => F) (fun i => Y.cone (B i) (f i)) C ∧ C.sites = Y.sites ∧ C.Valid W.ground U ∧ C.IsSlim W.ground v ∧
      (∀ a, (C.term a).IsGood W.ground (pathSize G ι v k)) ∧ ∃ p', IsPath W.ground v ∅ p' ∧ sitesOf p' = sitesOf p ∧ ∀ a, ∃ X R X' R',
        (Term.mk C.toStop X R).OnPath W.ground U p' ∧ (Term.mk C.toStop X' R').OnPath W.ground U p' ∧ C.source a = Lin.Sub.prod X X' ∧ C.rel a = Lin.Sub.prod R R' := by
  have e := (oy 0).last
  obtain _ | ⟨T, l⟩ := p; simp at e
  replace e : l.getLastD T = Y.toStop := by simpa [List.getLast?_cons, Complex.term] using e
  obtain ⟨T', t, s, w⟩ := W.exists_stop q.1; obtain ⟨l', h, r, d, z⟩ := W.exists_path q.2.2
  have q' : IsPath W.ground v ∅ (T' :: l') := ⟨w, by simp, s ▸ r⟩
  obtain ⟨z, x⟩ := e ▸ z T T' t s
  obtain ⟨C, j, m⟩ := exists_isLim (K := fun _ => F) c u z
  have path {n} [Finite n] {Z : ℕ → Term Ω G P ι n} (v : ∀ i, (Z i).Valid F U) (o : ∀ i, (Z i).OnPath F U (T :: l)) :
      ∃ X R, Lim (fun i => (Z i).source) X ∧ Lim (fun i => (Z i).rel) R ∧ (Term.mk C.toStop X R).OnPath W.ground U (T' :: l') := by
    have a := Lim.of_on (𝒰 := 𝒰) u fun i => On.mono (v i).on_source Set.sdiff_subset
    have b := Lim.of_on (𝒰 := 𝒰) u fun i => (v i).on_rel
    refine ⟨_, _, a, b, Term.IsLim.onPath W.isLim (Y := Z) ⟨?_, a, b⟩ (h.cons t) q' u (fun {t t'} g a b i => ?_) (by simp [List.getLast?_cons, j]) (.of_forall o)⟩
    · have (i : ℕ) : (Z i).toStop = Y.toStop := Option.some_injective _ ((o i).last.symm.trans (oy 0).last)
      simpa only [this, j] using z
    · rw [List.suffix_iff_eq_drop.1 (a i), List.suffix_iff_eq_drop.1 b, g.length, List.length_cons, List.length_cons, h.length 0]
      cases l'.length + 1 - t'.length; exacts [congr($s ∪ $(d 0)).symm, (d _).symm]
  have slim : C.IsSlim W.ground v := have ⟨_, _, _, _, o⟩ := path (fun _ => y.term 0) fun _ => oy 0; o.isSlim q'
  refine ⟨C, m, j ▸ x, m.valid W.isLim c slim fun _ => j ▸ x.symm, slim, fun i => ?_, _, q', congr($s ∪ $(d 0)), fun i =>
    have ⟨X, R, x, r, o⟩ := path (fun _ => y.term i) fun _ => oy i; have ⟨X', R', x', r', o'⟩ := path (b · |>.term (i - 1)) (ob · _)
    ⟨X, R, X', R', o, o', (m.term i).source.eq.symm.trans (x.prod x').eq, (m.term i).rel.eq.symm.trans (r.prod r').eq⟩⟩
  obtain ⟨X, R, x, r, o⟩ := path (fun _ => y.term i) fun _ => oy i
  obtain ⟨X', R', x', r', o'⟩ := path (fun j => (b j).term (i - 1)) (ob · _)
  have a : (T' :: l').length ≤ k := (h.cons t).length 0 ▸ a
  convert (o.isGood q' a).prod (o'.isGood q' a) using 1
  exact congr(Term.mk _ $((m.term i).source.congr (x.prod x') (.of_forall fun _ => rfl)) $((m.term i).rel.congr (r.prod r') (.of_forall fun _ => rfl)))

theorem dist_sup (A B A' B' : Ω.Sub n) : dist (A ⊔ B) (A' ⊔ B') ≤ dist A A' + dist B B' := by
  simpa using dist_finsetSup (s := .univ) (a := (cond · A B)) (b := (cond · A' B'))

theorem dist_inf (A B A' B' : Ω.Sub n) : dist (A ⊓ B) (A' ⊓ B') ≤ dist A A' + dist B B' := by
  simpa using dist_finsetInf (s := .univ) (a := (cond · A B)) (b := (cond · A' B'))

theorem dist_prod_bot (X : Ω.Sub n) (Y : Ω.Sub n') : dist (X.prod Y) (X.prod ⊥) = rk Y := by simp [dist_prod]

theorem Complex.dist_bounds_cone {Y : Complex Ω G P ι n} {B : Complex Ω G P ι n'} {f} (e : B.toStop = Y.toStop) (b : B.Valid F U) (a) :
    dist ((Y.cone B f).bounds a) ((Y.bounds a).prod ⊥) ≤ rk (B.top (a - 1)) + rk (B.top a) := by
  have : (Y.bounds a).prod (⊥ : Ω.Sub n') = (Y.rel a).prod ⊥ ⊔ ((Y.cone B f).d a).image ((Y.top (a + 1)).prod ⊥) := by
    simp only [← map_inl, bounds, Lin.Sub.map_sup]; congr 1
    simp only [← Lin.Map.image_ofMat, ← Lin.Map.image_comp]; congr 1; ext1 x; simp
  rw [this, bounds]; grw [dist_sup, Lin.Map.dist_image_le]
  rw [cone_rel, cone_top e, dist_prod_bot, dist_prod_bot]; gcongr; exacts [(b.term _).rel_le, le_rfl]

end SteinbergForms.Cycle
