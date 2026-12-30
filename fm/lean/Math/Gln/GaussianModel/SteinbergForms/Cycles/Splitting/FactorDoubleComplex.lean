import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.DoubleComplexProductFactors
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.FittingLemma
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.LeavesInForest

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P I J C : Type} [MulAction G P] [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J]
  [Fintype C] [LinearOrder C] {S : Variety Ω G P} {F : S.Ground} {ε K : ℝ} {X : Ω.Sub Unit}
set_option linter.unusedSectionVars false

theorem cut_map {J : Type} [DecidableEq J] (e : I ↪ J) {A B : Finset J → Ω.Sub Unit} {A' : Finset I → Ω.Sub Unit} (h : ∀ s ≠ univ, A' s = A (s.map e)) (s t) :
    cut A' (B <| ·.map e) s t = cut A B (s.map e) (t.map e) := by
  simp only [cut, sup_map, Function.comp_def, ← map_erase, fun i => h (s.erase i) (ne_of_mem_of_not_mem' (mem_univ i) (by simp)).symm]

theorem Regular.map {J : Type} [DecidableEq J] {A B : Finset J → Ω.Sub Unit} (r : Regular A B ε) (e : I ↪ J) {A' : Finset I → Ω.Sub Unit}
    (h : ∀ s ≠ univ, A' s = A (s.map e)) : Regular A' (B <| ·.map e) ε := fun s t c l n => by
  rw [cut_map e h, cut_map e h, h s (by rintro rfl; simp at n), map_insert]; exact r _ _ _ (by simpa) (by simpa)

theorem mem_space {ι : Type} [Fintype ι] {M : Tuple Ω G P ι} {x} : x ∈ M.space ↔ ∀ i, x ∈ (M.frame i).space := by simp [Tuple.space]

variable (F I J) in
structure Scene where
  (M T : Tuple Ω G P (Fin 2))
  ψ : Fin 2 → Cell G
  L : Leaves Ω G P (Option I ⊕ J) (Fin 2)
  p : Pick Ω G (Option I ⊕ J) (Fin 2)
  (U V : Set Site)
  γ : Finset (Option I) → Cell G
  off : L.Off F (U ∪ V ∪ M.sites)
  valid : p.Valid L F.const (U ∪ V ∪ M.sites)
  apart : (T.frame 0).sites ⊆ U ∧ (T.frame 1).sites ⊆ V ∧ Disjoint U V ∧ Disjoint (U ∪ V) M.sites
  mem (k) : M.frame k ∈ F.frames ∧ T.frame k ∈ F.frames
  fits (k) : S.Fits (M.frame k) (ψ k) ∧ S.Fits (T.frame k) (ψ k) ∧ ∀ s, S.Fits (M.frame k) (γ s)
  marks : L.marks = Sum.elim (fun _ => univ) fun _ => {0}

namespace Scene
variable (s : Scene I J F) (e : C ↪ J)

def flags : Flags Ω (Option I ⊕ J) := s.valid.flags s.off
def eqs : Flags Ω (Option I) := s.flags.comap .inl
def factorRelation : Option I ⊕ J → Ω.Sub Unit := s.L.thinLeafRelation s.M.frame s.p.cell
abbrev leaf (k : Fin 2) (i : I) : Frame Ω G P := s.L.frame (.inl (some i)) k
def stem (k : Fin 2) (i : I) : Ω.Sub Unit := (s.M.frame k).D (s.leaf k i) (s.p.cell (.inl (some i)) k)
abbrev D (β : Cell G) : Ω.Sub Unit := (s.M.frame 0).D (s.M.frame 1) β
def factorRelations (k : Fin 2) : Ω.Sub Unit := (s.M.frame k).D (s.T.frame k) (s.ψ k)
def own : Set Site := s.M.sites ∪ ⋃ c, s.flags.sites c
def sites : Set Site := s.T.sites ∪ s.own

theorem countable : s.sites.Countable := s.T.countable.union (s.M.countable.union (Set.countable_iUnion fun c =>
  (Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Frame.countable _).union (s.valid.countable c)))

theorem far (c) : Disjoint (s.U ∪ s.V ∪ s.M.sites) (s.flags.sites c) := (s.off.disjoint c).union_right (s.valid.off c)
theorem sub_T : s.T.sites ⊆ s.U ∪ s.V := s.T.sites_subset.2 (Fin.forall_fin_two.2 ⟨le_sup_of_le_left s.apart.1, le_sup_of_le_right s.apart.2.1⟩)
theorem sub_M (k) : (s.M.frame k).sites ⊆ s.U ∪ s.V ∪ s.M.sites := le_sup_of_le_right (s.M.subset_sites k)
theorem flags_sites_subset_factorSites (c) : s.flags.sites c ⊆ s.own := le_sup_of_le_right (Set.subset_iUnion _ c)

theorem ownSites_subset_sdiff : s.own ⊆ s.sites \ (s.U ∪ s.V) :=
  Set.subset_sdiff.2 ⟨le_sup_right, (s.apart.2.2.2.union_right (Set.disjoint_iUnion_right.2 fun c => (s.far c).mono_left le_sup_left)).symm⟩

theorem on_D (β) : On (s.U ∪ s.V ∪ s.M.sites) (s.D β) := On.mono (Frame.on_D ..) (Set.union_subset (s.sub_M 0) (s.sub_M 1))

theorem on_factorRelations (k) : On (s.U ∪ s.V ∪ s.M.sites) (s.factorRelations k) :=
  On.mono (Frame.on_D ..) (Set.union_subset (s.sub_M k) (le_sup_of_le_left ((s.T.subset_sites k).trans s.sub_T)))

theorem zone_D {A B : Frame Ω G P} {ψ R} (a : A.sites ⊆ R) (b : B.sites ⊆ R) (c : F.const (A.D B ψ)) : zone F.const R (A.D B ψ) :=
  ⟨c, On.mono (Frame.on_D ..) (Set.union_subset a b)⟩

def fanOn (B : Ω.Sub Unit) (o : On (s.U ∪ s.V ∪ s.M.sites) B) : Fan Ω J := ⟨s.flags.comap .inr, s.M.space, B, (s.factorRelation <| .inr ·),
  fun _ => s.valid.off_of s.off (On.inr s.M.on_space) _, fun _ => s.valid.off_of s.off o _, fun n => s.valid.on_compl_flag_sites_relation_of_ne s.off s.sub_M (Sum.inr_injective.ne n)⟩

def fan : Fan Ω J := s.fanOn ⊥ (Class.bot _)

def A (t : Finset (Option I)) : Ω.Sub Unit := s.eqs.corner s.eqs.one t ⊓ s.D (s.γ t)
def B (t : Finset (Option I)) : Ω.Sub Unit := t.sup (s.factorRelation <| .inl ·)

local notation "𝔽" => Finset.map Function.Embedding.some (univ : Finset I)

def top (t : Finset I) : Ω.Sub Unit := s.eqs.corner s.eqs.one (t.map .some) ⊓ s.M.space

def cocycles (a : Finset J) : Ω.Sub Unit :=
  s.top univ ⊓ cut s.A s.B (insert none 𝔽) 𝔽 ⊓ a.inf s.fan.two ⊓ a.inf (cut s.A s.B 𝔽 𝔽 ⊔ s.fan.tie ·) ⊓ aᶜ.inf s.fan.two

theorem base_of (h : On (s.U ∪ s.V ∪ s.M.sites) X) : s.fan.base X := s.fan.on_away fun _ _ => s.valid.off_of s.off h _

theorem base_corner (t) : s.fan.base (s.eqs.corner s.eqs.one t) :=
  have k {i X} (h : On (s.eqs.sites i) (X : Ω.Sub Unit)) : s.fan.base X := s.fan.on_away fun _ _ => On.compl h (s.flags.apart Sum.inr_ne_inl)
  Class.inf _ (Class.finsetInf _ fun i _ => k (s.eqs.on_space i)) (Class.finsetInf _ fun i _ => k (s.eqs.on_one i))

theorem base_A (t) : s.fan.base (s.A t) := Class.inf _ (s.base_corner t) (s.base_of (s.on_D _))
theorem base_top (t) : s.fan.base (s.top t) := Class.inf _ (s.base_corner _) (s.base_of (On.inr s.M.on_space))
theorem base_B (t) : s.fan.base (s.B t) := Class.finsetSup _ fun _ _ => s.fan.on_away fun _ _ => s.valid.on_compl_flag_sites_relation_of_ne s.off s.sub_M Sum.inl_ne_inr
theorem mono_B : Monotone s.B := fun _ _ => sup_mono
theorem D_le (β) : s.D β ≤ s.M.space := Finset.le_inf (by simp [Fin.forall_fin_two])
theorem relation_inl_eq (i) : s.factorRelation (.inl (some i)) = s.stem 0 i ⊔ s.stem 1 i := by simp [factorRelation, Leaves.thinLeafRelation, s.marks, Fin.univ_succ, stem]
theorem space_inl (i) : s.eqs.space (some i) = (s.leaf 0 i).space ⊓ (s.leaf 1 i).space := by simp [eqs, flags, Leaves.space, s.marks, Fin.univ_succ]

theorem w_inl (i) : s.eqs.w (some i) = (s.leaf 0 i).unit * (s.p.cell (.inl (some i)) 0).area * ((s.leaf 1 i).unit * (s.p.cell (.inl (some i)) 1).area) := by
  simp [eqs, flags, Leaves.jets, s.marks]

theorem space_inr (j) : s.fan.space j = (s.L.frame (.inr j) 0).space := by simp [fan, fanOn, flags, Leaves.space, s.marks]
theorem relation_inr_eq (j) : s.fan.tie j = (s.M.frame 0).D (s.L.frame (.inr j) 0) (s.p.cell (.inr j) 0) := by simp [fan, fanOn, factorRelation, Leaves.thinLeafRelation, s.marks]
theorem relation_le_space (j) : s.fan.tie j ≤ s.fan.space j := by simp [fan, fanOn, flags, factorRelation, Leaves.thinLeafRelation, Leaves.space, s.marks]
theorem sub_leaf (k i) : (s.leaf k i).sites ⊆ s.flags.sites (.inl (some i)) := le_sup_of_le_left (Leaves.subset_sites (by simp [s.marks]))
theorem B_map (t : Finset I) : s.B (t.map .some) = t.sup (s.stem 0) ⊔ t.sup (s.stem 1) := by rw [B, sup_map, ← sup_sup]; exact sup_congr rfl fun i _ => s.relation_inl_eq i

theorem corner_eq (x) (t : Finset (Option I ⊕ J)) : s.flags.corner x t = s.eqs.corner (x ∘ .inl) t.toLeft ⊓ s.fan.corner (x ∘ .inr) t.toRight := by
  ext; simpa [Flags.corner, eqs, fan, fanOn] using and_and_and_comm

theorem sup_tie_eq (t : Finset (Option I ⊕ J)) : t.sup s.factorRelation = s.B t.toLeft ⊔ t.toRight.sup s.fan.tie := eq_of_forall_ge_iff (by simp [B, fan, fanOn])
theorem weight_eq : s.L.weight s.p.cell = (∏ i, s.eqs.w i) * ∏ j, s.fan.w j := Fintype.prod_sum_type _

theorem mem_cocycles {a x} (h : x ∈ s.cocycles a) : x ∈ s.top univ ⊓ s.fan.corner s.fan.two ∅ := ⟨h.1.1.1.1, by
  rw [Flags.corner, compl_empty, ← union_compl a, inf_union, inf_empty]; exact ⟨trivial, h.1.1.2, h.2⟩⟩

def inner (t : Finset I) (u : Finset C) : Ω.Sub Unit :=
  (s.M.frame 0).space ⊓ t.inf (s.leaf 0 · |>.space) ⊓ univ.inf (s.fan.space <| e ·) ⊓ uᶜ.inf (s.fan.two <| e ·)

def innerRelations (t : Finset I) (u : Finset C) : Ω.Sub Unit := t.sup (s.stem 0) ⊔ u.sup (s.fan.tie <| e ·)

def outer (t : Finset I) : Ω.Sub Unit := (s.M.frame 1).space ⊓ t.inf (s.leaf 1 · |>.space) ⊓ (t.map .some)ᶜ.inf s.eqs.one ⊓ (univ.map e)ᶜ.inf s.fan.two
def outerRelations (t : Finset I) : Ω.Sub Unit := t.sup (s.stem 1) ⊔ (univ.map e)ᶜ.sup s.fan.one

theorem inner_inf (t u) : s.inner e t u ⊓ s.outer e t = s.top t ⊓ s.fan.corner s.fan.two (u.map e) := by
  have k : (univ.map e)ᶜ.inf s.fan.two ≤ (univ.map e)ᶜ.inf s.fan.space := inf_mono_fun fun j _ => s.fan.two_le j
  rw [s.fan.corner_eq s.fan.two_le, show (u.map e)ᶜ = uᶜ.map e ∪ (univ.map e)ᶜ by clear * -; ext; have := e.injective; simp; grind,
    ← union_compl (univ.map e), inf_union, inf_union, inf_inf_inf_comm (Finset.inf ..), inf_eq_right.2 k]
  ext; simp only [inner, outer, top, Flags.corner, inf_map, Lin.Sub.mem_inf, mem_finsetInf, Function.comp_apply, Function.Embedding.some_apply, space_inl,
    mem_space, Fin.forall_fin_two, imp_and, forall_and]
  exact iff_of_eq (by ac_rfl)

theorem excess_outerRelations (t) : exc (s.outer e t) (s.outerRelations e t) =
    exc ((s.M.frame 1).space ⊓ t.inf (s.leaf 1 · |>.space)) (t.sup (s.stem 1)) * (∏ i ∈ (t.map .some)ᶜ, s.eqs.w i) * ∏ j ∈ (univ.map e)ᶜ, s.fan.w j := by
  have star {c : Option I ⊕ J} (n : ∀ i ∈ t, c ≠ .inl (some i)) : On (s.flags.sites c)ᶜ ((s.M.frame 1).space ⊓ t.inf (s.leaf 1 · |>.space)) ∧ On (s.flags.sites c)ᶜ (t.sup (s.stem 1)) :=
    have a := (s.far c).symm.mono_right (s.sub_M 1)
    have b (i : I) (m : i ∈ t) : Disjoint (s.flags.sites c) (s.leaf 1 i).sites := Disjoint.mono_right (s.sub_leaf 1 i) (s.flags.apart (n i m))
    ⟨Class.inf _ (On.compl (Frame.on_space _) a) (Class.finsetInf _ fun i m => On.compl (Frame.on_space _) (b i m)),
      Class.finsetSup _ fun i m => On.compl (Frame.on_D ..) (a.union_right (b i m))⟩
  have x (j : J) := star (c := .inr j) (by simp)
  have y (i) (m : i ∈ (t.map .some)ᶜ) := star (c := .inl i) (by rintro j k ⟨⟩; simp [k] at m)
  rw [← s.fan.quotRank_inf_two_sup_one_eq_prod, ← s.eqs.rk_inf_one, ← excess_inf_eq_mul_rank (s.eqs.on_away (y · · |>.1)) (s.eqs.on_away (y · · |>.2)) (s.eqs.on_inf s.eqs.on_one)]
  exact excess_inf_sup_eq_mul₅ (s.fan.on_away fun j _ => Class.inf _ (x j).1 (Class.finsetInf _ fun i _ => On.compl (s.eqs.on_one i) (s.flags.apart Sum.inr_ne_inl)))
    (s.fan.on_away fun j _ => (x j).2) (s.fan.on_inf s.fan.on_two) (s.fan.on_sup le_rfl)

variable (ε K) in
structure Good : Prop where
  pos : 0 ≤ ε
  one_le : 1 ≤ K
  const (c k) : F.const ((s.M.frame k).D (s.L.frame c k) (s.p.cell c k))
  mono (t u) : t ⊆ u → s.A t ≤ s.A u ⊔ s.B u
  bare : Regular (fun t : Finset (Option I ⊕ J) => s.A t.toLeft ⊓ s.fan.corner s.fan.one t.toRight) (fun t => s.B t.toLeft ⊔ t.toRight.sup s.fan.tie)
    (ε * (∏ i, s.eqs.w i) * ∏ j, s.fan.w j)
  hung : Regular (fun t : Finset (Option I ⊕ J) => s.A t.toLeft ⊓ s.T.space ⊓ s.fan.corner s.fan.one t.toRight)
    (fun t => s.B t.toLeft ⊔ univ.sup s.factorRelations ⊔ t.toRight.sup s.fan.tie) (ε * (∏ i, s.eqs.w i) * ∏ j, s.fan.w j)
  size (t : Finset _) : exc (t.inf s.flags.space ⊓ s.M.space) (t.sup s.factorRelation) ≤ K * ∏ c ∈ t, s.flags.w c

theorem zone_space (c) : zone F.const (s.flags.sites c) (s.flags.space c) := ⟨Class.finsetInf _ fun k _ => F.const_space (s.off.mem c k), s.flags.on_space c⟩

theorem zone_flags (t u) : zone F.const s.own (s.eqs.corner s.eqs.one t) ∧ zone F.const s.own (s.fan.corner s.fan.two u) :=
  ⟨Class.inf _ (Class.finsetInf _ fun _ _ => zone_mono (s.flags_sites_subset_factorSites _) (s.zone_space _)) (Class.finsetInf _ fun _ _ => zone_mono (s.flags_sites_subset_factorSites _) (s.valid.one _).1),
    Class.inf _ (Class.finsetInf _ fun _ _ => zone_mono (s.flags_sites_subset_factorSites _) (s.zone_space _)) (Class.finsetInf _ fun _ _ => zone_mono (s.flags_sites_subset_factorSites _) (s.valid.two _).1)⟩

theorem zone_top (t) : zone F.const s.own (s.top t) := Class.inf _ (s.zone_flags _ ∅).1 ⟨s.M.const_space (s.mem · |>.1), On.inl s.M.on_space⟩

theorem zone_A (t) : zone F.const s.own (s.A t) := Class.inf _ (s.zone_flags _ ∅).1 (zone_D (le_sup_of_le_left (s.M.subset_sites 0))
  (le_sup_of_le_left (s.M.subset_sites 1)) (F.const_D (s.mem 0).1 (s.mem 1).1 (s.M.disjoint zero_ne_one) ((s.fits 0).2.2 t) ((s.fits 1).2.2 t)))

theorem on_sites_attachedRelation (k) : On s.sites (s.factorRelations k) :=
  On.mono (Frame.on_D ..) (Set.union_subset (le_sup_of_le_right (le_sup_of_le_left (s.M.subset_sites k))) (le_sup_of_le_left (s.T.subset_sites k)))

namespace Good
variable {s} (g : s.Good ε K)
include g

theorem zone_const_relation (c) : zone F.const s.own (s.factorRelation c) := Class.finsetSup _ fun k m =>
  zone_D (le_sup_of_le_left (s.M.subset_sites k)) ((le_sup_of_le_left (Leaves.subset_sites m)).trans (s.flags_sites_subset_factorSites c)) (g.const c k)

theorem zone_B (t) : zone F.const s.own (s.B t) := Class.finsetSup _ fun _ _ => g.zone_const_relation _

theorem zone_cocycles (a) : zone F.const s.own (s.cocycles a) :=
  have two (a : Finset J) := Class.finsetInf (s := a) _ fun j _ => zone_mono (s.flags_sites_subset_factorSites (.inr j)) (s.valid.two _).1
  Class.inf _ (Class.inf _ (Class.inf _ (Class.inf _ (s.zone_top _) (class_cut _ s.zone_A g.zone_B)) (two _))
    (Class.finsetInf _ fun _ _ => Class.sup _ (class_cut _ s.zone_A g.zone_B) (g.zone_const_relation _))) (two _)

theorem exists_outer (t : Finset I) : ∃ O ⊆ s.sites \ s.U, (∀ u, zone F.const (s.sites \ (O ∪ s.V)) ((s.T.frame 0).space ⊓ s.inner e t u) ∧
    zone F.const (s.sites \ (O ∪ s.V)) (s.factorRelations 0 ⊔ s.innerRelations e t u)) ∧ On O (s.outer e t) ∧ On O (s.factorRelations 1 ⊔ s.outerRelations e t) := by
  let o : Option I ⊕ J → Set Site := Sum.elim (fun i => if i ∈ t.map .some then (s.L.frame (.inl i) 1).sites else s.eqs.sites i)
    fun j => if j ∈ univ.map e then ∅ else s.fan.sites j
  let R := ⋃ c, o c ∩ s.flags.sites c
  have r : R ⊆ ⋃ c, s.flags.sites c := Set.iUnion_mono fun _ => inf_le_right
  have far := Set.disjoint_iUnion_right.2 s.far
  obtain ⟨u, v, uv, d⟩ := s.apart
  have m₀ := s.M.subset_sites 0; have m₁ := s.M.subset_sites 1; have t₀ := s.T.subset_sites 0; have t₁ := s.T.subset_sites 1; have dm := s.M.disjoint zero_ne_one
  let O := (s.M.frame 1).sites ∪ (s.T.frame 1).sites ∪ R
  have out {c X} (a : On (o c) (X : Ω.Sub Unit)) (b : On (s.flags.sites c) X) : On O X :=
    On.inr (On.mono (On.inter a b) (Set.subset_iUnion (fun c => o c ∩ s.flags.sites c) c))
  have inn {c Q} (a : Q ⊆ s.flags.sites c) (b : Disjoint Q (o c)) : Q ⊆ s.sites \ (O ∪ s.V) := by
    have x : Disjoint Q R := Set.disjoint_iUnion_right.2 fun k => (eq_or_ne c k).elim (· ▸ b.mono_right inf_le_left) fun n => (s.flags.apart n).mono a inf_le_right
    have y := a.trans (Set.subset_iUnion _ c)
    unfold O sites own; sites
  have root : (s.M.frame 0).sites ⊆ s.sites \ (O ∪ s.V) ∧ (s.T.frame 0).sites ⊆ s.sites \ (O ∪ s.V) := by unfold O sites own; constructor <;> sites
  have left (i) (m : i ∈ t) := inn (s.sub_leaf 0 i) (by simpa [o, m] using s.off.apart (i := (_, 0)) (j := (_, 1)) (by simp))
  have right (i) (m : i ∈ t) : (s.leaf 1 i).sites ⊆ O := le_sup_of_le_right (Set.subset_iUnion_of_subset _ (le_inf (by simp [o, m]) (s.sub_leaf 1 i)))
  have fan (j) := inn (c := .inr (e j)) le_rfl (by simp [o])
  have other {j X} (m : j ∈ (univ.map e)ᶜ) (h : On (s.fan.sites j) X) := out (c := .inr j) (by simpa only [o, Sum.elim_inr, mem_compl.1 m, ite_false]) h
  refine ⟨O, by unfold O sites own; sites, fun u => ⟨?_, ?_⟩, ?_, ?_⟩
  · have space {A : Frame Ω G P} (m : A ∈ F.frames) {Q} (l : A.sites ⊆ Q) : zone F.const Q A.space := ⟨F.const_space m, On.mono A.on_space l⟩
    exact Class.inf _ (space (s.mem 0).2 root.2) (Class.inf _ (Class.inf _ (Class.inf _ (space (s.mem 0).1 root.1)
      (Class.finsetInf _ fun i m => space (s.off.mem ..) (left i m))) (Class.finsetInf _ fun j _ => zone_mono (fan j) (s.zone_space _)))
        (Class.finsetInf _ fun j _ => zone_mono (fan j) (s.valid.two _).1))
  · refine Class.sup _ (zone_D root.1 root.2 (F.const_D (s.mem 0).1 (s.mem 0).2 (by sites) (s.fits 0).1 (s.fits 0).2.1)) (Class.sup _
      (Class.finsetSup _ fun i m => zone_D root.1 (left i m) (g.const ..)) (Class.finsetSup _ fun j _ => Class.finsetSup _ fun k m => ?_))
    obtain rfl : k = 0 := by simpa [s.marks] using m
    exact zone_D root.1 ((le_sup_of_le_left (Leaves.subset_sites m)).trans (fan j)) (g.const ..)
  · exact Class.inf _ (Class.inf _ (Class.inf _ (On.inl (On.inl (Frame.on_space _))) (Class.finsetInf _ fun i m => On.mono (Frame.on_space _) (right i m)))
      (Class.finsetInf _ fun i m => out (c := .inl i) (by simpa only [o, Sum.elim_inl, mem_compl.1 m, ite_false] using s.eqs.on_one i) (s.eqs.on_one i)))
        (Class.finsetInf _ fun j m => other m (s.fan.on_two j))
  exact Class.sup _ (On.inl (Frame.on_D ..)) (Class.sup _ (Class.finsetSup _ fun i m => On.mono (Frame.on_D ..) (sup_le (le_sup_of_le_left le_sup_left) (right i m)))
    (Class.finsetSup _ fun j m => other m (s.fan.on_one j)))

theorem attachedRelations_face_bound (u : Finset J) : Regular (s.A · ⊓ s.T.space ⊓ u.inf s.fan.space) (s.B · ⊔ univ.sup s.factorRelations ⊔ u.sup s.fan.tie) (ε * (∏ i, s.eqs.w i) * ∏ j ∈ u, s.fan.w j) ∧
    Regular (s.A · ⊓ s.T.space ⊓ s.fan.corner s.fan.two u) (s.B · ⊔ univ.sup s.factorRelations ⊔ u.sup s.fan.tie) (2 ^ Fintype.card J * (ε * ∏ i, s.eqs.w i) * ∏ j, s.fan.w j) := by
  have ind {X} (h : zone F.const s.own (X : Ω.Sub Unit)) := On.indep (On.mono h.2 s.ownSites_subset_sdiff) (On.mono s.T.on_space s.sub_T) Set.disjoint_sdiff_left
  exact (s.fan.regular_face (fun t => Class.inf _ (s.base_A t) (s.base_of (On.inl (On.mono s.T.on_space s.sub_T))))
    (fun t => Class.sup _ (s.base_B t) (Class.finsetSup _ fun k _ => s.base_of (s.on_factorRelations k))) (fun t u l => (inf_le_inf_right _ (g.mono t u l)).trans <|
      (Indep.sup_inf (ind (s.zone_A u)) (ind (g.zone_B u))).trans_le (sup_le_sup_left (inf_le_left.trans le_sup_left) _)) (s.mono_B.sup monotone_const) g.hung u).imp_right
        (· (mul_nonneg g.pos (s.eqs.prod_pos _).le))

set_option maxHeartbeats 600000 in
def factor (slide : s.M.space ⊓ s.T.space ⊓ X ≤ s.D (s.γ 𝔽) ⊓ s.T.space ⊔ univ.sup s.factorRelations) :
    Factor I C F.const s.sites s.U s.V s.T.space X ε (2 ^ Fintype.card (Option I ⊕ J) * K * s.L.weight s.p.cell) := by
  let A (t : Finset I) := if t = univ then s.top t else s.A (t.map .some)
  have hi (t) : A t ≤ s.top t := ite_le_sup .. |>.trans (sup_le le_rfl (inf_le_inf_left _ (s.D_le _)))
  have lo (t : Finset I) : s.A (t.map .some) ≤ A t := (le_inf (inf_le_inf_left _ (s.D_le _)) le_rfl).trans (inf_le_ite ..)
  have le (t u) := (inf_le_inf_right _ (hi t)).trans (s.inner_inf e t u).ge
  have same (Y : Ω.Sub Unit) (t) (n : t ≠ univ) : A t ⊓ Y = s.A (t.map .some) ⊓ Y := by simp [A, n]
  have same' (Y : Ω.Sub Unit) (t) (n : t ≠ univ) : A t ⊓ Y ⊓ s.T.space = s.A (t.map .some) ⊓ s.T.space ⊓ Y := by rw [same Y t n, inf_right_comm]
  have mb : Monotone fun p : Finset I × Finset C => s.B (p.1.map .some) ⊔ (p.2.map e).sup s.fan.tie :=
    fun _ _ l => sup_le_sup (s.mono_B (map_subset_map.2 l.1)) (sup_mono (map_subset_map.2 l.2))
  have err : 2 ^ Fintype.card J * (ε * ∏ i, s.eqs.w i) * ∏ j, s.fan.w j ≤ ε * (2 ^ Fintype.card (Option I ⊕ J) * K * s.L.weight s.p.cell) := by
    have := s.eqs.prod_pos univ; have := s.fan.prod_pos univ; have := g.pos
    grw [weight_eq, ← g.one_le, Fintype.card_sum, ← Nat.le_add_left]; exacts [le_of_eq (by ring), one_le_two]
  refine ⟨((s.T.frame 0).space ⊓ s.inner e · ·), (s.factorRelations 0 ⊔ s.innerRelations e · ·), fun t u => A t ⊓ s.fan.corner s.fan.two (u.map e),
    fun t u => s.B (t.map .some) ⊔ (u.map e).sup s.fan.tie, fun t u => s.B (t.map .some) ⊔ univ.sup s.factorRelations ⊔ (u.map e).sup s.fan.tie, s.outer e,
    (s.factorRelations 1 ⊔ s.outerRelations e ·), s.cocycles (univ.map e), g.exists_outer e, fun t u => ?_, zone_mono s.ownSites_subset_sdiff (g.zone_cocycles _),
    fun _ _ _ l => inf_le_inf_left _ (inf_le_inf_left _ (inf_mono (compl_subset_compl.2 l))), fun _ _ _ l => ?_,
    fun _ _ l => sup_le_sup_left (sup_le_sup (sup_mono l.1) (sup_mono l.2)) _, fun t u l => inf_le_inf_right _ fun x h => ?_,
    fun _ _ l => sup_le_sup_left (sup_le_sup_right (sup_mono l) _) _, mb,
    fun _ _ l => (sup_right_comm ..).trans_le ((sup_le_sup_right (mb l) _).trans_eq (sup_right_comm ..)), fun {t u a b} l k => ?_, fun t u => ?_,
    fun u => ⟨(((s.fan.regular_face s.base_A s.base_B g.mono s.mono_B g.bare _).2 (mul_nonneg g.pos (s.eqs.prod_pos _).le)).le err).map _ (same _),
      ((g.attachedRelations_face_bound _).2.le err).map _ (same' _)⟩,
    fun t u => ⟨(le t u).trans inf_le_right, fun x h => ⟨s.T.space_le 0 h.2, (le t u h.1).1⟩, sup_le_sup_right le_sup_left _, ?_⟩,
    fun x h => by simpa only [A, ite_true, map_empty] using s.mem_cocycles h, fun {u} ⟨j, m⟩ x h => ?_, ?_⟩
  · have ties := Class.finsetSup (s := u.map e) _ fun j _ => g.zone_const_relation (.inr j)
    exact ⟨zone_mono s.ownSites_subset_sdiff (Class.inf _ (by unfold A; split_ifs; exacts [s.zone_top _, s.zone_A _]) (s.zone_flags ∅ _).2),
      zone_mono s.ownSites_subset_sdiff (Class.sup _ (g.zone_B _) ties), Class.sup _ (Class.sup _ (On.inr (g.zone_B _).2) (Class.finsetSup _ fun k _ => s.on_sites_attachedRelation k)) (On.inr ties.2)⟩
  · simp only [inf_assoc, inner_inf]
    exact inf_le_inf_left _ (inf_le_inf_right _ (inf_le_inf_right _ (s.eqs.corner_mono (s.eqs.one_le.trans s.eqs.two_le) (map_subset_map.2 l))))
  · refine ⟨⟨h.1.1, mem_finsetInf.2 fun i _ => ?_⟩, inf_mono (f := s.eqs.one) (compl_subset_compl.2 (map_subset_map.2 l)) h.2⟩
    by_cases m : i ∈ t
    exacts [mem_finsetInf.1 h.1.2 i m, ((s.space_inl i).le (s.eqs.two_le _ (s.eqs.one_le _ (mem_finsetInf.1 h.2 (some i) (by simpa))))).2]
  · have : A t ≤ A u ⊔ s.B (u.map .some) := by
      obtain rfl | n := eq_or_ne t univ
      exacts [univ_subset_iff.1 l ▸ le_sup_left, (ite_eq_right n).trans_le ((g.mono _ _ (map_subset_map.2 l)).trans (sup_le_sup_right (lo u) _))]
    have o : On (s.fan.away univ)ᶜ (s.fan.corner s.fan.two (b.map e)) := Class.inf _ (Class.finsetInf _ fun j _ => s.fan.on_near (mem_univ j) (s.fan.on_space j))
      (Class.finsetInf _ fun j _ => s.fan.on_near (mem_univ j) (s.fan.on_two j))
    exact (inf_le_inf this (s.fan.corner_mono s.fan.two_le (map_subset_map.2 k))).trans <| (Indep.sup_inf (On.indep_compl (by unfold A; split_ifs; exacts [s.base_top _, s.base_A _]) o)
      (On.indep_compl (s.base_B _) o)).trans_le (sup_le_sup_left (inf_le_left.trans le_sup_left) _)
  · let r := (t.map .some).disjSum (u.map e)
    have := excess_inf_eq_mul_rank (Class.inf _ (Class.finsetInf (s := r) _ fun c m => s.flags.on_far (notMem_compl.2 m) (s.flags.on_space c))
      (s.flags.on_away fun c _ => s.valid.off_of s.off (On.inr s.M.on_space) c)) (A' := r.sup s.factorRelation) (s.flags.on_away fun c n => Class.finsetSup _ fun _ m =>
        s.valid.on_compl_flag_sites_relation_of_ne s.off s.sub_M (ne_of_mem_of_not_mem m (mem_compl.1 n))) (s.flags.on_inf s.flags.on_two)
    refine (excess_mono₃ ?_ (by rw [sup_tie_eq, toLeft_disjSum, toRight_disjSum])).trans (this.trans_le ((mul_le_mul (g.size r) (s.flags.rk_inf_two _) (rk_nonneg _)
      ((exc_nonneg ..).trans (g.size r))).trans_eq (by rw [mul_mul_mul_comm, prod_mul_prod_compl, mul_comm K]; rfl)))
    rw [inf_right_comm, ← Flags.corner, corner_eq, toLeft_disjSum, toRight_disjSum, inf_right_comm]
    exact inf_le_inf_right _ ((hi t).trans (inf_le_inf_right _ (inf_le_inf_left _ (inf_mono_fun fun i _ => s.eqs.one_le i))))
  · simp only [B_map, innerRelations, outerRelations, sup_map, Function.comp_def, show univ.sup s.factorRelations = s.factorRelations 0 ⊔ s.factorRelations 1 by simp [Fin.univ_succ]]
    clear * -; order
  · rw [cut_map (A := (s.A · ⊓ _)) (B := (s.B · ⊔ _)) _ (same _)]
    exact (s.fan.corner_inf_cut s.relation_le_space s.base_A s.base_B (mem_map_of_mem e m)
      ⟨(s.mem_cocycles h).2, mem_finsetInf.1 h.1.2 _ (mem_map_of_mem e (mem_univ j))⟩)
  have h := (g.attachedRelations_face_bound ∅).1 𝔽 𝔽 none subset_rfl (by simp)
  simp only [inf_empty, sup_empty, inf_top_eq, sup_bot_eq, prod_empty, mul_one] at h
  have a (t) := Class.inf _ (s.base_A t) (s.base_of (On.inl (On.mono s.T.on_space s.sub_T)))
  have b (t) := Class.sup _ (s.base_B t) (Class.finsetSup (s := univ) _ fun k _ => s.base_of (s.on_factorRelations k))
  have eq : s.fan.corner s.fan.two ∅ = univ.inf s.fan.two := by simp [Flags.corner]
  have o := s.fan.on_inf (s := univ) s.fan.on_two
  refine le_trans ?_ ((excess_inf_eq_mul_rank (Class.inf _ (a _) (class_cut _ a b)) (class_cut _ a b) o).trans_le <|
    (mul_le_mul h (s.fan.rk_inf_two _) (rk_nonneg _) ((exc_nonneg ..).trans h)).trans (le_of_eq_of_le (by ring) err))
  rw [cut_map (A := (s.A · ⊓ s.T.space ⊓ _)) (B := (s.B · ⊔ univ.sup s.factorRelations ⊔ _)) _ (same' _), map_empty, sup_empty, eq]
  rw [excess_inf_eq_mul_rank (Class.inf _ (a _) (class_cut _ a b)) (class_cut _ a b) o, ← excess_sup_left₄ (s.A _ ⊓ _ ⊓ _),
    ← excess_inf_eq_mul_rank (Class.sup _ (Class.inf _ (a 𝔽) (class_cut _ a b)) (class_cut _ a b)) (class_cut _ a b) o]
  refine excess_le_of_inf (fun x h => Lin.Sub.mem_inf.2 ⟨?_, eq.le (s.mem_cocycles h.1.1).2⟩) fun x h =>
    ((inf_cut a b o (Class.bot _)).ge ⟨eq.le (s.mem_cocycles h.1.1.1).2, inl h.2⟩).2
  have ind {X} (h : On (s.U ∪ s.V ∪ s.M.sites) (X : Ω.Sub Unit)) : Indep X (s.eqs.corner s.eqs.one 𝔽) := On.indep_compl h <| Class.inf _
    (Class.finsetInf _ fun i _ => On.compl (s.eqs.on_space i) (s.far _)) (Class.finsetInf _ fun i _ => On.compl (s.eqs.on_one i) (s.far _))
  have top := (s.mem_cocycles h.1.1).1
  obtain ⟨y, i, j⟩ := mem_sup_iff.1 ((Indep.sup_inf (ind (Class.inf _ (s.on_D _) (On.inl (On.mono s.T.on_space s.sub_T))))
    (ind (Class.finsetSup _ fun k _ => s.on_factorRelations k))).le ⟨slide ⟨⟨top.2, h.1.2⟩, h.2⟩, top.1⟩)
  have c := ((inf_cut (s.zone_A · |>.2) (g.zone_B · |>.2) (On.compl s.T.on_space (Set.disjoint_sdiff_left.mono s.ownSites_subset_sdiff s.sub_T)) (Class.bot _)).ge
    ⟨h.1.2, inl h.1.1.1.1.1.2⟩).2
  exact mem_sup_iff.2 ⟨y, inl (inr i.1), Lin.Sub.mem_inf.2 ⟨⟨⟨j.2, j.1.1⟩, j.1.2⟩, sub_mem (mem_of c (sup_le_sup_right (sup_le_sup_left bot_le _) _)) (inl (inr i.1))⟩⟩

end Good
end Scene
end SteinbergForms.Cycle.Split
