import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.Flags
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.MinimalCohomology
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarProperties

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Frame

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P I J κ V E : Type} [MulAction G P] [Fintype I] [Fintype J] [Fintype κ] [Fintype V]
  [Fintype E] {S : Variety Ω G P} {F : S.Ground} {U : Set Site} {k : SubField Ω} {ε η : ℝ} (L : Leaves Ω G P I κ)
set_option linter.unusedSectionVars false

def restrict {U : I → Set Site} {N : I → Ω.Sub Unit} {r : I → ℝ} (e : J ↪ I) (x : Choice U N r) : Choice (U ∘ e) (N ∘ e) (r ∘ e) :=
  ⟨x.sub ∘ e, x.spare ∘ e, fun _ => x.countable _, fun _ _ => x.fresh .., fun _ _ n => x.disjoint (e.injective.ne n), fun _ => x.on_sub _, fun _ => x.le _, fun _ => x.rk_sub _⟩

theorem tendsto_restrict {U : I → Set Site} {N : I → Ω.Sub Unit} {r : I → ℝ} (e : J ↪ I) : Tendsto (restrict e : Choice U N r → _) (Choice.general k) (Choice.general k) :=
  .inf (.inf (tendsto_principal_principal.2 fun _ h _ => h _) (tendsto_iInf_iInf fun _ => tendsto_principal_principal.2 fun _ h _ => h _))
    (tendsto_iInf_iInf fun _ => tendsto_iInf_iInf fun _ => tendsto_principal_principal.2 fun _ h _ => h _)

theorem general_comp {U : I → Set Site} {N : I → Ω.Sub Unit} {r : I → ℝ} {U' N' r'} (e : J ↪ I) (u : ∀ j, U' j = U (e j)) (n : ∀ j, N' j = N (e j))
    (s : ∀ j, r' j = r (e j)) {q : (J → Ω.Sub Unit) → Prop} (h : ∀ᶠ x : Choice U' N' r' in Choice.general k, q x.sub) :
    ∀ᶠ x : Choice U N r in Choice.general k, q (x.sub ∘ e) := by
  obtain rfl := funext u; obtain rfl := funext n; obtain rfl := funext s
  exact (tendsto_restrict e).eventually h

variable (G I κ) in
abbrev thins : Filter (I → κ → Cell G) := .pi fun _ => .pi fun _ => G.thin

theorem tendsto_thins (i k) : Tendsto (· i k) (thins G I κ) G.thin := 
  (tendsto_eval_pi (fun _ : κ => G.thin) k).comp (tendsto_eval_pi (fun _ : I => .pi fun _ : κ => G.thin) i)

structure Pick.Valid (p : Pick Ω G I κ) (L : Leaves Ω G P I κ) (k : SubField Ω) (U : Set Site) : Prop where
  ne (i c) : p.cell i c ≠ 0
  countable (i) : (p.spare i).Countable
  fresh (i j) : Disjoint (L.sites i) (p.spare j)
  off (i) : Disjoint U (p.spare i)
  disjoint : Pairwise fun i j => Disjoint (p.spare i) (p.spare j)
  one (i) : zone k (L.sites i ∪ p.spare i) (p.one i) ∧ p.one i ≤ p.two i ∧ rk (p.one i) = L.jets p.cell i
  two (i) : zone k (L.sites i ∪ p.spare i) (p.two i) ∧ p.two i ≤ L.range i ∧ rk (p.two i) = 2 * L.jets p.cell i

namespace Leaves
variable {L}

theorem eventually_cell {q : _ → Prop} (h : ∀ᶠ α in thins G I κ, q α) : ∀ᶠ p in L.picks k, q p.cell :=
  eventually_bind.2 (h.mono fun _ h => eventually_map.2 (.of_forall fun _ => h))

theorem tendsto_cell : Tendsto Pick.cell (L.picks k) (thins G I κ) := fun _ => eventually_cell

variable (L) in
def comap (e : J ↪ I) : Leaves Ω G P J κ := ⟨L.marks ∘ e, L.frame ∘ e, L.range ∘ e⟩

theorem Off.comap (o : L.Off F U) (e : J ↪ I) : (L.comap e).Off F U :=
  ⟨fun _ => o.mem _, fun _ => o.off _, fun _ _ n => o.apart ((e.injective.prodMap Function.injective_id).ne n), fun _ => o.nonempty _, fun _ => o.range _⟩

theorem eventually_comap (e : J ↪ I) {q : _ → Prop} (h : ∀ᶠ p in (L.comap e).picks k, q p) : ∀ᶠ p in L.picks k, q ⟨p.cell ∘ e, p.one ∘ e, p.two ∘ e, p.spare ∘ e⟩ :=
  eventually_bind.2 <| ((tendsto_pi.2 fun j => tendsto_eval_pi (fun _ : I => .pi fun _ : κ => G.thin) (e j)).eventually (eventually_bind.1 h)).mono fun α h =>
    eventually_map.2 <| eventually_inf_principal.2 <| (((tendsto_restrict (U := L.sites) (r := L.jets α) e).prodMap
      (tendsto_restrict (U := L.sites) (r := (2 * L.jets α ·)) e)).eventually (eventually_inf_principal.1 (eventually_map.1 h))).mono
        fun _ h l => h ⟨fun _ => l.1 _, congrArg (· ∘ e) l.2⟩

theorem eventually_one {q : _ → _ → Prop} (h : ∀ᶠ α in thins G I κ, ∀ᶠ x : Choice L.sites L.range (L.jets α) in Choice.general k, q α x.sub) :
    ∀ᶠ p in L.picks k, q p.cell p.one := eventually_bind.2 (h.mono fun _ h => eventually_map.2 (mem_inf_of_left (h.prod_inl _)))

theorem eventually_two {q : _ → _ → Prop} (h : ∀ᶠ α in thins G I κ, ∀ᶠ x : Choice L.sites L.range (2 * L.jets α ·) in Choice.general k, q α x.sub) :
    ∀ᶠ p in L.picks k, q p.cell p.two := eventually_bind.2 (h.mono fun _ h => eventually_map.2 (mem_inf_of_left (h.prod_inr _)))

theorem eventually_valid (u : U.Countable) : ∀ᶠ p in L.picks k, p.Valid L k U := eventually_bind.2 <|
  (eventually_all.2 fun i => eventually_all.2 fun c => (tendsto_thins i c).eventually Cell.thin_ne_zero).mono fun _ n => eventually_map.2 <|
    eventually_inf_principal.2 <| ((Choice.eventually_const.and (Choice.eventually_fresh u)).prod_mk Choice.eventually_const).mono fun ⟨x, y⟩ h l =>
      ⟨n, x.countable, x.fresh, h.1.2, x.disjoint, fun i => ⟨⟨h.1.1 i, x.on_sub i⟩, l.1 i, x.rk_sub i⟩,
        fun i => ⟨⟨h.2 i, by simpa only [show x.spare = y.spare from l.2] using y.on_sub i⟩, y.le i, y.rk_sub i⟩⟩

theorem subset_sites {i c} (m : c ∈ L.marks i) : (L.frame i c).sites ⊆ L.sites i := Set.subset_biUnion_of_mem (u := (L.frame i · |>.sites)) m
theorem on_space (i) : On (L.sites i) (L.space i) := Class.finsetInf _ fun _ m => On.mono (Frame.on_space _) (subset_sites m)

theorem on_leaf_relation {M : κ → Frame Ω G P} (l : ∀ c, (M c).sites ⊆ U) (α i) : On (U ∪ L.sites i) (L.thinLeafRelation M α i) :=
  Class.finsetSup _ fun c m => On.mono (on_D ..) (Set.union_subset_union (l c) (subset_sites m))

theorem Off.disjoint (o : L.Off F U) (i) : Disjoint U (L.sites i) := by simp [sites, o.off]

theorem Off.pairwise (o : L.Off F U) {i j} (n : i ≠ j) : Disjoint (L.sites i) (L.sites j) := by
  simpa [sites] using fun b _ a _ => o.apart (i := (i, a)) (j := (j, b)) (by simp [n])

end Leaves

namespace Pick.Valid
variable {L} {p : Pick Ω G I κ} (v : p.Valid L k U) (o : L.Off F U)

@[simps] def flags : Flags Ω I where
  space := L.space
  one := p.one
  two := p.two
  w := L.jets p.cell
  sites i := L.sites i ∪ p.spare i
  apart i j n := ((o.pairwise n).union_right (v.fresh i j)).union_left ((v.fresh j i).symm.union_right (v.disjoint n))
  on_space i := On.inl (L.on_space i)
  on_one i := (v.one i).1.2
  on_two i := (v.two i).1.2
  one_le i := (v.one i).2.1
  two_le i := (v.two i).2.1.trans (o.range i).2.2.1
  pos i := prod_pos fun c _ => mul_pos (unit_pos _) (Cell.area_pos.2 (v.ne i c))
  rk_one i := (v.one i).2.2
  rk_two i := (v.two i).2.2

theorem off_of {X : Ω.Sub Unit} (h : On U X) (i) : On ((v.flags o).sites i)ᶜ X := On.compl h ((o.disjoint i).union_right (v.off i)).symm

theorem on_compl_flag_sites_relation_of_ne {M : κ → Frame Ω G P} (l : ∀ c, (M c).sites ⊆ U) {i j} (n : i ≠ j) : On ((v.flags o).sites j)ᶜ (L.thinLeafRelation M p.cell i) :=
  On.compl (L.on_leaf_relation l ..) (((o.disjoint j).union_right (v.off j)).symm.union_right (((v.flags o).apart n.symm).mono_right Set.subset_union_left))

theorem corner [DecidableEq I] (x s) : L.corner x s = (v.flags o).corner x s := by rw [Leaves.corner, inf_ite]; congr 2 <;> ext <;> simp

end Pick.Valid

namespace Leaves
variable (W : Forest G V E) (T : V → Frame Ω G P) (mark : κ → V) (e : J ↪ I) (u : Finset (I × κ)) (α : I → κ → Cell G)

abbrev Leaf : Type := (Σ j, L.marks (e j)) ⊕ u

variable {L e u} in
@[simp] def place : L.Leaf e u → I × κ
  | .inl p => (e p.1, p.2)
  | .inr p => p

def frames : V ⊕ L.Leaf e u → Frame Ω G P := Sum.elim T fun c => L.frame (place c).1 (place c).2

@[simps] def twigs : Twigs G (V ⊕ L.Leaf e u) (E ⊕ L.Leaf e u) J where
  src := .inl ∘ Sum.elim W.src (mark <| place · |>.2)
  tip := Sum.map W.tip id
  cell := Sum.elim W.cell fun c => α (place c).1 (place c).2
  injective := W.injective.sumMap Function.injective_id
  depth := have ⟨d, h⟩ := W.depth; ⟨Sum.elim d fun c => d (mark (place c).2) + 1, Sum.forall.2 ⟨h, fun _ => Nat.lt_succ_self _⟩⟩
  thin := univ.map .inr
  edges j := univ.map ((Function.Embedding.sigmaMk j).trans (.trans .inl .inr))
  subset j := forall_mem_map.2 fun _ _ => mem_map_of_mem _ (mem_univ _)
  disjoint i j n := Finset.disjoint_left.2 (forall_mem_map.2 (by simp [n.symm]))
  leaf {c} h := by obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 h; exact fun _ => Sum.inl_ne_inr

local notation "𝒯" => Leaves.twigs L W mark e u α
local notation "ℱ" => Leaves.frames L T e u

theorem colouredForest_sites (j) : Twigs.sites 𝒯 ℱ j = L.sites (e j) := by ext; simp only [Twigs.sites, Set.mem_iUnion₂, exists_prop, twigs_edges, Finset.mem_map]; simp [-Sum.exists, frames, sites]
theorem colouredForest_space (j) : Twigs.space 𝒯 ℱ j = L.space (e j) := (inf_map ..).trans (inf_attach _ (L.frame (e j) · |>.space))
theorem colouredForest_jets (j) : Twigs.jets 𝒯 ℱ j = L.jets α (e j) := (Finset.prod_map ..).trans (prod_attach _ fun c => (L.frame (e j) c).unit * (α (e j) c).area)
theorem colouredForest_width (j) : Twigs.width 𝒯 ℱ j = ∑ c ∈ L.marks (e j), (L.frame (e j) c).width := (sum_map ..).trans (sum_attach _ (L.frame (e j) · |>.width))

theorem colouredForest_joint : joint ℱ = joint T ⊓ (u.inf fun c => (L.frame c.1 c.2).space) ⊓ univ.inf fun j => L.space (e j) := by
  ext; simp [joint, frames, space, Sigma.forall]; tauto

theorem colouredForest_rel (s) : Twigs.rel 𝒯 ℱ s = (univ.sup fun c => W.diag T c (W.cell c)) ⊔ (u.sup fun c => (T (mark c.2)).D (L.frame c.1 c.2) (α c.1 c.2)) ⊔
    s.sup fun j => L.thinLeafRelation (T ∘ mark) α (e j) := eq_of_forall_ge_iff fun X => by
  have key (i j c) : .inr (.inl ⟨i, c⟩) ∈ Twigs.edges 𝒯 j ↔ j = i := ⟨by simp +contextual, by rintro rfl; exact mem_map_of_mem _ (mem_univ c)⟩
  simp only [Twigs.rel, Finset.sup_le_iff, mem_filter_univ, Sum.forall, Sigma.forall, key]
  simp [Forest.diag, frames, thinLeafRelation, and_assoc]; exact fun _ => and_comm.trans (and_congr_right' (forall_congr' fun _ => ⟨fun h a b c => h b c a, fun h a b c => h c a b⟩))

theorem twigs_unit {t : Width} (p : t.Pos) : Twigs.unit 𝒯 ℱ t =
    (∏ v, (T v).unit * G.vol t) * ((∏ j, L.jets α (e j)) * ∏ c ∈ u, (L.frame c.1 c.2).unit * (α c.1 c.2).area) := by
  have := G.vol_pos p
  have (a b : ℝ) : a * G.vol t * (b / G.vol t) = a * b := by field_simp
  rw [Twigs.unit, Fintype.prod_sum_type, twigs_thin, Finset.prod_map, mul_assoc, ← prod_mul_distrib]
  simp only [this, Fintype.prod_sum_type, Fintype.prod_sigma, jets, ← prod_coe_sort u, ← prod_coe_sort (L.marks _)]; rfl

theorem load_eq [DecidableEq V] (v) : W.load v = ∑ c, if W.src c = v ∨ W.tip c = v then (W.cell c).peak else 0 := by rw [Forest.load, sum_filter]; congr!

variable {W T} in
theorem const_diag (w : W.Wide S.toFrames T) (m : ∀ v, T v ∈ F.frames) (c) : F.const (W.diag T c (W.cell c)) := by
  classical
  have l {v} (k : W.src c = v ∨ W.tip c = v) : S.bound • (W.cell c).peak ≤ (T v).width :=
    (smul_le_smul_of_nonneg_left (single_le_sum (f := (W.cell · |>.peak)) (fun c _ => Cell.peak_nonneg _) (by simpa)) S.bound_pos.le).trans (w.wide v)
  have key {u v ψ} (n : u ≠ v) (a : S.bound • Cell.peak ψ ≤ (T u).width) (b : S.bound • ψ.peak ≤ (T v).width) {g h : G}
      (s : ∀ x ∈ ψ.supp, g * x * h ∈ S.nhd) : F.const ((T u).D (T v) ψ) := by
    have k : ((g • ψ).about h).supp ⊆ S.nhd := fun x i => by rw [Cell.supp_about_eq, Cell.supp_translate_eq] at i; simpa using s _ i
    have x := F.translate_mem (m u) h; have y := F.translate_mem (m v) g⁻¹
    simpa [D_translate, Cell.translate_about, Cell.about_about] using F.const_D x y (w.sites n) ⟨F.subset x, k, by simpa⟩ ⟨F.subset y, k, by simpa⟩
  have n : W.src c ≠ W.tip c := W.depth.elim fun d h => ne_of_apply_ne d (h c).ne
  obtain ⟨g, h, s | s⟩ := w.small c
  · exact key n (l (by simp)) (l (by simp)) s
  · simpa using key (ψ := (W.cell c).star) (g := g) (h := h) n.symm (by simpa using l (by simp)) (by simpa using l (by simp))
      fun x i => by simpa using s x⁻¹ (by simpa [Cell.supp_star_eq] using i)

variable (F U) in
structure Hang : Prop extends L.Off F U where
  countable : U.Countable
  wide : W.Wide S.toFrames T
  frame (v) : T v ∈ F.frames ∧ (T v).sites ⊆ U
  spare (c a) : S.bound * W.load (mark c) a < (T (mark c)).width a

namespace Hang
variable {L W T mark u} (h : Hang F U L W T mark) (d : ∀ c ∈ u, ∀ j, e j ≠ c.1)
include h d

theorem family : S.IsFamily ℱ := by
  have inj : (place : L.Leaf e u → _).Injective := by
    rintro (⟨i, a⟩ | a) (⟨j, b⟩ | b) k
    · obtain rfl := e.injective (congrArg Prod.fst k); simpa using k
    exacts [(d _ b.2 _ (congrArg Prod.fst k)).elim, (d _ a.2 _ (congrArg Prod.fst k).symm).elim, congrArg _ (Subtype.ext k)]
  refine ⟨Sum.forall.2 ⟨h.wide.mem, fun _ => F.subset (h.mem ..)⟩, ?_⟩
  rintro (a | a) (b | b) n
  exacts [h.wide.sites (by simpa using n), (h.off ..).mono_left (h.frame a).2, ((h.off ..).mono_left (h.frame b).2).symm, h.apart (inj.ne (ne_of_apply_ne _ n))]

theorem tendsto_load (v) : Tendsto (fun α => (L.twigs W mark e u α).load v) (thins G I κ) (𝓝 (Sum.elim W.load 0 v)) := by
  classical
  simp only [load_eq, Fintype.sum_sum_type (α₁ := E)]
  rw [show Sum.elim W.load 0 v = Sum.elim W.load 0 v + ∑ _ : L.Leaf e u, 0 by simp]
  refine Tendsto.add (tendsto_const_nhds.congr fun _ => by cases v <;> simp [load_eq]) (tendsto_finsetSum _ fun c _ => ?_)
  simp only [twigs_src, twigs_tip]
  split_ifs; exacts [Cell.tendsto_peak_thin.comp (tendsto_thins ..), tendsto_const_nhds]

theorem fits {t : Width} (p : 0 < η) (l : ∀ v, (ℱ v).width ≤ t) : ∀ᶠ α in thins G I κ, (L.twigs W mark e u α).Fits S.toFrames ℱ η t := by
  have load (v a) : ∀ᶠ α in thins G I κ, S.bound * (L.twigs W mark e u α).load v a ≤ (ℱ v).width a := by
    have k (l : _ < (ℱ v).width a) := ((tendsto_pi_nhds.1 (h.tendsto_load e d v) a).const_mul S.bound).eventually_le_const l
    have := (ℱ v).width_pos a
    obtain v | c := v; swap; · exact k (by simpa)
    by_cases m : ∃ c, mark c = v
    · obtain ⟨c, rfl⟩ := m; exact k (h.spare c a)
    refine .of_forall fun _ => le_of_eq_of_le ?_ (h.wide.wide v a)
    classical
    simp [-place, load_eq, Fintype.sum_sum_type (α₁ := E), not_exists.1 m]
    exact .inl (sum_congr rfl fun _ _ => congrFun (if_congr (or_congr_right Sum.inl_injective.eq_iff) rfl rfl) a)
  filter_upwards [eventually_all.2 (eventually_all.2 <| load ·), eventually_all.2 fun i => eventually_all.2 fun c => (tendsto_thins i c).eventually <|
    (Cell.thin_support S.nhd_mem).and ((Cell.thin_peak_le ((T (mark c)).width_pos.smul p)).and (Cell.thin_peak_le ((L.frame i c).width_pos.smul p)))] with α a b
  exact ⟨⟨h.family e d, Sum.forall.2 ⟨h.wide.small, fun c => ⟨1, 1, .inl fun _ m => by simpa using (b _ _).1 m⟩⟩, a⟩, l,
    fun m => by obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 m; exact (b _ _).1, fun m => by obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 m; exact (b _ _).2⟩

omit d in
theorem frames_mem : ∀ v, ℱ v ∈ F.frames := Sum.forall.2 ⟨(h.frame · |>.1), fun _ => h.mem ..⟩

omit d in
variable {α} in
theorem general [LinearOrder J] {t s c} {ρ : ℕ} {r} (f : Twigs.Fits S.toFrames 𝒯 ℱ η t) (k : Twigs.CohLe 𝒯 ℱ (fun _ => ρ) s c) (l : c < ε)
    (range : ∀ j, L.range (e j) = L.space (e j)) (rank : ∀ i, ρ * L.jets α i = r i) :
    ∀ᶠ x : Choice L.sites L.range r in Choice.general F.const, ∀ n ∈ s, Twigs.coh 𝒯 ℱ (x.sub ∘ e) n ≤ ε :=
  general_comp (q := fun x => ∀ n ∈ s, Twigs.coh 𝒯 ℱ x n ≤ ε) e (colouredForest_sites _ _ _ _ _ _ _) (fun _ => by rw [colouredForest_space, range])
    (fun _ => by rw [colouredForest_jets, rank]) <| (k.eventually f.sites (fun v => F.const_space (h.frames_mem e v)) (const_diag f.toWide (h.frames_mem e))
      (sub_pos.2 l)).mono fun x k _ m => (single_le_sum (f := Twigs.coh 𝒯 ℱ x.sub) (fun _ _ => Cube.coh_nonneg ..) m).trans (k.trans_eq (add_sub_cancel ..))

end Hang
end Leaves
end SteinbergForms.Cycle.Split
