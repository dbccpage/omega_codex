import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Sheaves
import Gln.GaussianModel.SteinbergRankThree.Surface.Sections

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Divisor

noncomputable section

variable {Ω : Lin} [Tensor Ω] {h : ℕ} {f : Ω.Map Unit Unit} {X X' Y Y' : Ω.Sub Unit} {R Q : Set Site}

theorem image_le_of_off (o : On R f.graph) (x : On Q X) (d : Disjoint R Q) : f.image X ≤ X := by
  have e := map_inf_pow (f := .fst) (On.indep o x d)
  rw [pow_unit] at e
  refine Lin.Map.image_le_iff.2 fun x m => ?_
  obtain ⟨z, ⟨g, p⟩, rfl⟩ := e.ge ⟨⟨Sum.elim x (f x), Lin.Map.mem_graph.2 rfl, by simp⟩, m⟩
  have := mem_pow.1 p (.inr ())
  have g := Lin.Map.mem_graph.1 g
  simp_all [Function.comp_def]

omit [Tensor Ω] in
theorem image_inf_le (x : f.image X ≤ X') (y : f.image Y ≤ Y') : f.image (X ⊓ Y) ≤ X' ⊓ Y' :=
  le_inf ((f.image_mono inf_le_left).trans x) ((f.image_mono inf_le_right).trans y)

omit [Tensor Ω] in
theorem image_finsetInf_le {α : Type*} {s : Finset α} {X Y : α → Ω.Sub Unit} (l : ∀ i ∈ s, f.image (X i) ≤ Y i) : f.image (s.inf X) ≤ s.inf Y :=
  Finset.le_inf fun i m => (f.image_mono (inf_le m)).trans (l i m)

omit [Tensor Ω] in
theorem image_finsetSup_le {α : Type*} {s : Finset α} {X Y : α → Ω.Sub Unit} (l : ∀ i ∈ s, f.image (X i) ≤ Y i) : f.image (s.sup X) ≤ s.sup Y :=
  Lin.Map.image_le_iff.2 (Finset.sup_le fun i m => Lin.Map.image_le_iff.1 ((l i m).trans (le_sup m)))

theorem Exact.of_eq {t t' : ℕ → Fin h → Ω.Map Unit Unit} {N Z N' Z' ε ε'} (x : Exact t N Z ε) (l : ε ≤ ε') (e : ∀ a < h, t a = t' a)
    (n : ∀ a ≤ h, N a = N' a) (z : ∀ a ≤ h, Z a = Z' a) : Exact t' N' Z' ε' := by
  have c (I : Finset (Fin h)) : #I ≤ h := card_finset_fin_le I
  have k : koszul t = koszul t' := funext₂ fun f I => sum_congr rfl fun i m => by rw [e _ ((card_erase_lt_of_mem m).trans_le (c I))]
  obtain ⟨R, r, x⟩ := x
  exact ⟨R, r.trans l, by simpa only [k, n _ (c _), z _ (c _)] using x⟩

theorem excess_finsetInf {α : Type*} {s : Finset α} {X Y : α → Ω.Sub Unit} {R : α → Set Site} (d : Pairwise fun i j => Disjoint (R i) (R j))
    (o : ∀ i ∈ s, On (R i) (X i) ∧ On (R i) (Y i)) : exc (s.inf X) (s.sup Y) = ∏ i ∈ s, exc (X i) (Y i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n k =>
    rw [forall_mem_cons] at o
    have e j (m : j ∈ s) : R j ⊆ (R i)ᶜ := (d (ne_of_mem_of_not_mem m n).symm).subset_compl_left
    rw [prod_cons, ← k o.2, inf_cons, sup_cons, excess_inf_sup_of_on_compl₂ o.1.1 o.1.2 (Class.finsetInf _ fun j m => On.mono (o.2 j m).1 (e j m))
      (Class.finsetSup _ fun j m => On.mono (o.2 j m).2 (e j m))]

variable [Complete Ω]

variable {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {T T' L : Frame Ω G P} {β : Profile G}

theorem IsLocal.of_off (c : v.const f.graph) (o : On R f.graph) (d : Disjoint R T.sites) : IsLocal v f T T :=
  ⟨c, image_le_of_off o T.on_space d, fun _ => image_le_of_off o (T.on_K ..) d⟩

theorem IsLocal.image_D [IsRich Ω] (l : IsLocal v f T T') (s : IsLocal v f L L) (m : L ∈ v.frames) (t : T ∈ v.frames) (t' : T' ∈ v.frames)
    (d : Disjoint L.sites T.sites) (d' : Disjoint L.sites T'.sites) (a : S.Fits L β) (b : S.Fits T β) (b' : S.Fits T' β) :
    f.image (L.D T β) ≤ L.D T' β := by
  rw [← v.Γ_K m t d a b, ← v.Γ_K m t' d' a b']
  have x := v.isSection_Γ m (A := T.K v.pt β) ⟨v.field_K t β, On.mono (T.on_K ..) d.subset_compl_left⟩
  refine Surface.Var.IsSection.le_Γ ⟨Class.relImage _ l.const x.const, (f.image_mono x.le).trans (by simpa using s.space), fun p => (x.thin p).mono fun α e => ?_⟩
  refine le_trans ((excess_mono₃ le_rfl ?_).trans (f.excess_image_le₄ ..)) e
  simpa only [Frame.mark, pow_unit, Lin.Map.image_sup] using sup_le_sup (s.K α) (image_inf_le (l.K β) s.space)

variable (Ω G P) in
structure Part where
  space : Ω.Sub Unit
  ties : Frame Ω G P → Ω.Sub Unit
  unit : ℝ
  sites : Set Site

namespace Part

variable (v) in
structure Fine (p : Part Ω G P) (T : Frame Ω G P) : Prop where
  const_space : v.const p.space
  const_starRelations : v.const (p.ties T)
  on_space : On p.sites p.space
  on_ties : On (T.sites ∪ p.sites) (p.ties T)

structure Takes (f : Ω.Map Unit Unit) (T T' : Frame Ω G P) (p p' : Part Ω G P) : Prop where
  frame : f.image T.space ≤ T'.space
  space : f.image p.space ≤ p'.space
  ties : f.image (p.ties T) ≤ p'.ties T'

end Part

namespace Root

variable (r : Root Ω G P)

@[simps] def part (β : Profile G) (Q : Set Site) : Part Ω G P := ⟨r.source, (r.rootRelations · β), r.unit, Q⟩

variable (v) in
structure Lies (Q : Set Site) : Prop where
  mem : r.frame ∈ v.frames
  subset : r.sites ⊆ Q
  sites_le : r.frame.sites ⊆ Q
  const_source : v.const r.source
  const_null : v.const r.null
  on_source : On Q r.source
  on_null : On Q r.null
  unit_pos : 0 < r.unit

namespace Lies

variable {r} (l : r.Lies v Q)

include l

theorem fine (a : S.Fits r.frame β) (m : T ∈ v.frames) (b : S.Fits T β) (d : Disjoint Q T.sites) : (r.part β Q).Fine v T :=
  ⟨l.const_source, Class.sup _ (v.const_D l.mem m (d.mono_left l.sites_le) a b) l.const_null, l.on_source, Class.sup _
    (On.mono (Frame.on_D ..) (Set.union_subset (l.sites_le.trans Set.subset_union_right) Set.subset_union_left)) (On.mono l.on_null Set.subset_union_right)⟩

theorem takes [IsRich Ω] (a : S.Fits r.frame β) (i : IsLocal v f T T') (o : On R f.graph) (d : Disjoint R Q)
    (t : T ∈ v.frames ∧ S.Fits T β ∧ Disjoint Q T.sites) (t' : T' ∈ v.frames ∧ S.Fits T' β ∧ Disjoint Q T'.sites) :
    Part.Takes f T T' (r.part β Q) (r.part β Q) :=
  ⟨i.space, image_le_of_off o l.on_source d, (f.image_sup ..).trans_le <| sup_le_sup (i.image_D (.of_off i.const o (d.mono_right l.sites_le)) l.mem t.1 t'.1
    (t.2.2.mono_left l.sites_le) (t'.2.2.mono_left l.sites_le) a t.2.1 t'.2.1) (image_le_of_off o l.on_null d)⟩

theorem excess_rootRelations_le (d : Disjoint T.sites Q) (β) : exc (T.space ⊓ r.source) (r.rootRelations T β) ≤ rk T.space * exc r.source r.null :=
  (excess_mono₃ le_rfl le_sup_right).trans_eq <| by
    simpa using excess_inf_sup_of_on_compl₂ (A := ⊥) T.on_space (Class.bot _) (On.mono l.on_source d.subset_compl_left) (On.mono l.on_null d.subset_compl_left)

end Lies

end Root

namespace Branch

variable {𝓛 : LeafFamily v} {J : ℕ} (b : Branch 𝓛 J) (k : Fin J → ℕ)

@[simps] def part (β : Profile G) : Part Ω G P := ⟨b.space k, (b.branchRelations k · β), b.unit, b.sites⟩

theorem countable : b.sites.Countable := b.root.countable.union (Set.countable_iUnion fun j => (b.leaf j).countable)

theorem root_le : b.root.sites ⊆ b.sites := Set.subset_union_left

theorem leaf_le (j) : (b.leaf j).sites ⊆ b.sites := Set.subset_union_of_subset_right (Set.subset_iUnion (fun j => (b.leaf j).sites) j) _

theorem frame_le (j a) : ((b.leaf j).frame a).sites ⊆ b.sites := ((b.leaf j).sites_le a).trans (b.leaf_le j)

theorem unit_pos : 0 < b.unit :=
  mul_pos (b.root.rk_space ▸ mul_pos b.root.unit_pos (pow_pos b.root.width_pos 2)) (Stars.jets_pos _ b.ne_zero)

theorem on_space : On b.sites (b.space k) :=
  Class.inf _ (On.mono b.root.on_space b.root_le) (Class.finsetInf _ fun j _ => On.mono (Frame.on_space _) (b.frame_le j _))

theorem on_inner : On b.sites (Stars.starRelations₂ b.root (fun j => (b.leaf j).frame (k j)) b.α) :=
  Class.finsetSup _ fun j _ => On.mono (Frame.on_D ..) (Set.union_subset b.root_le (b.frame_le j _))

structure Hangs (T : Frame Ω G P) (β : Profile G) : Prop where
  mem : T ∈ v.frames
  apart : Disjoint b.sites T.sites
  fits : S.Fits T β
  leaf (j) : S.Fits ((b.leaf j).frame (k j)) (b.α j)
  wide : S.bound * (β.peak + ∑ j, (b.α j).peak) ≤ b.root.width

namespace Hangs

variable {b k} {k' : Fin J → ℕ} (x : b.Hangs k T β)

include x

theorem isStar : S.IsStar b.root (fun o : Option _ => o.elim T fun j => (b.leaf j).frame (k j)) (·.elim β b.α) where
  mem := v.subset b.root_mem
  wide := by simpa using x.wide
  fits o := o.rec x.fits x.leaf
  root o := o.rec (x.apart.mono_left b.root_le) fun j => (b.apart j).mono_right ((b.leaf j).sites_le _)
  leaves := by
    rintro (_ | i) (_ | j) n
    exacts [(n rfl).elim, (x.apart.mono_left (b.frame_le ..)).symm, x.apart.mono_left (b.frame_le ..),
      (b.disjoint fun e => n (congrArg _ e)).mono (Leaf.sites_le ..) (Leaf.sites_le ..)]

theorem root (o : Option (Fin J)) : S.Fits b.root (o.elim β b.α) :=
  ⟨x.isStar.mem, (x.isStar.fits o).small, (mul_le_mul_of_nonneg_left (single_le_sum (f := fun o : Option _ => (o.elim β b.α).peak) (by simp) (mem_univ o))
    (zero_le_one.trans S.one_le_bound)).trans x.isStar.wide⟩

theorem fine : (b.part k β).Fine v T where
  const_space := Class.inf _ (v.const_space b.root_mem) (Class.finsetInf _ fun _ _ => v.const_space (Leaf.mem ..))
  const_starRelations := Class.sup _ (v.const_D b.root_mem x.mem (x.isStar.root none) (x.root none) x.fits)
    (Class.finsetSup _ fun j _ => v.const_D b.root_mem (Leaf.mem ..) (x.isStar.root (some j)) (x.root (some j)) (x.leaf j))
  on_space := b.on_space k
  on_ties := Class.sup _ (On.mono (Frame.on_D ..) (Set.union_subset (b.root_le.trans Set.subset_union_right) Set.subset_union_left))
    (On.mono (b.on_inner k) Set.subset_union_right)

theorem excess_branchRelations_le : exc (T.space ⊓ b.space k) (b.branchRelations k T β) ≤ T.unit * β.area * b.unit *
    ((b.root.width + (T.width + S.bound * β.peak + ∑ j, (((b.leaf j).frame (k j)).width + S.bound * (b.α j).peak))) / b.root.width) ^ 2 := by
  have p := b.root.width_pos
  convert S.star_le x.isStar using 1
  · simp [space, branchRelations, Stars.spaces, Stars.starRelations₂, univ_option, insertNone, inf_left_comm, Function.comp_def]
  · simp [unit, Stars.jets, Frame.rk_space, Leaf.unit_eq _ (k _)]; field_simp

variable [IsRich Ω]

theorem takes (y : b.Hangs k T' β) (i : IsLocal v f T T') (o : On R f.graph) (d : Disjoint R b.sites) : Part.Takes f T T' (b.part k β) (b.part k β) :=
  ⟨i.space, image_le_of_off o (b.on_space k) d, (f.image_sup ..).trans_le <| sup_le_sup
    (i.image_D (.of_off i.const o (d.mono_right b.root_le)) b.root_mem x.mem y.mem (x.isStar.root none) (y.isStar.root none)
      (x.root none) x.fits y.fits) (image_le_of_off o (b.on_inner k) d)⟩

theorem takes_leaf (y : b.Hangs k' T β) {j} (e : k' = k + Pi.single j 1) (c) : Part.Takes ((b.leaf j).op (k j) c) T T (b.part k β) (b.part k' β) := by
  have o := (b.leaf j).on_op (k j) c
  have r := IsLocal.of_off ((b.leaf j).isLocal _ c).const o (b.apart j).symm
  have l (i) : IsLocal v ((b.leaf j).op (k j) c) ((b.leaf i).frame (k i)) ((b.leaf i).frame (k' i)) := by
    obtain rfl | n := eq_or_ne i j
    · simpa [e] using (b.leaf i).isLocal (k i) c
    · simpa [e, n] using IsLocal.of_off ((b.leaf j).isLocal _ c).const o ((b.disjoint n.symm).mono_right (Leaf.sites_le _ (k i)))
  have d := x.apart.mono_left (b.leaf_le j)
  exact ⟨image_le_of_off o T.on_space d, image_inf_le r.space (image_finsetInf_le fun i _ => (l i).space), (Lin.Map.image_sup ..).trans_le <| sup_le_sup
    (image_le_of_off o (Frame.on_D ..) (Set.disjoint_union_right.2 ⟨(b.apart j).symm, d⟩)) <| image_finsetSup_le fun i _ =>
      (l i).image_D r b.root_mem (Leaf.mem ..) (Leaf.mem ..) (x.isStar.root (some i)) (y.isStar.root (some i)) (x.root (some i)) (x.leaf i) (y.leaf i)⟩

end Hangs

end Branch

end

end SteinbergRankThree.Picard.Modules
