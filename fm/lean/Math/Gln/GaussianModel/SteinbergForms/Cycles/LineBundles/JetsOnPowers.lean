import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.JetRankInequalities
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.GenericPoints
import Gln.GaussianModel.SteinbergForms.Cycles.Basic

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell Stars

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι κ μ J : Type} [MulAction G P] [Fintype ι] [Finite κ] [Finite μ] [Fintype J]
  {S : Variety Ω G P} {A A' Y Y' : Ω.Sub κ} {ε δ : ℝ}

variable (G ι) in
abbrev thins : Filter (ι → Cell G) := .pi fun _ => G.thin

def areas (β : ι → Cell G) : ℝ := ∏ i, (β i).area

theorem areas_nonneg (β : ι → Cell G) : 0 ≤ areas β := prod_nonneg fun _ _ => area_nonneg _

theorem thins_pos : ∀ᶠ β in thins G ι, 0 < areas β := (eventually_pi fun _ => Cell.thin_ne_zero).mono fun _ h => prod_pos fun i _ => area_pos.2 (h i)

theorem sup_fibres {α : Type*} [CompleteLattice α] [DecidableEq ι] (φ : J → ι) (f : ι → J → α) :
    (univ.sup fun i => univ.sup fun a : {a // φ a = i} => f i a) = univ.sup fun a => f (φ a) a := eq_of_forall_ge_iff (by simp; grind)

theorem inf_fibres {α : Type*} [CompleteLattice α] [DecidableEq ι] (φ : J → ι) (f : J → α) :
    (univ.inf fun i => univ.inf fun a : {a // φ a = i} => f a) = univ.inf f := sup_fibres (α := αᵒᵈ) φ fun _ => f

def knots (T : Tuple Ω G P ι) (L : J → Frame Ω G P) (α : J → Cell G) (φ : J → ι) : Ω.Sub Unit := univ.sup fun a => (T.frame (φ a)).D (L a) (α a)

namespace Vars
variable (v : Vars ι S) (T : Tuple Ω G P ι) (β : ι → Cell G)

def kernels (L : J → Frame Ω G P) (α : J → Cell G) (φ : J → ι) : Ω.Sub Unit := univ.sup fun a => (L a).K (v.var (φ a)).pt (α a)

def K : Ω.Sub Unit := v.kernels T.frame β id

def share (Y A : Ω.Sub κ) : ℝ := exc Y (A ⊔ (v.K T β).pow κ) / areas β

theorem on_K : On T.sites (v.K T β) := Class.finsetSup _ fun i _ => On.mono ((T.frame i).on_K ..) (T.subset_sites i)

theorem excess_kernel_eq_prod : exc T.space (v.K T β) = ∏ i, exc (T.frame i).space ((T.frame i).K (v.var i).pt (β i)) :=
  excess_prod₂ T.disjoint (fun _ => Frame.on_space _) (fun _ => Frame.on_K ..) _

theorem excess_kernel_le₃ : exc T.space (v.K T β) ≤ T.unit * areas β := by
  rw [excess_kernel_eq_prod, Tuple.unit, areas, ← prod_mul_distrib]; gcongr
  exacts [by simp, Frame.excess_space_le₂ ..]

theorem share_nonneg (Y A : Ω.Sub κ) : 0 ≤ v.share T β Y A := div_nonneg (exc_nonneg ..) (areas_nonneg β)

@[gcongr] theorem share_mono (y : Y ≤ Y') (a : A' ≤ A) : v.share T β Y A ≤ v.share T β Y' A' := by
  have := areas_nonneg β; unfold share; gcongr

theorem share_le {c : ℝ} (p : 0 ≤ c) (h : exc Y (A ⊔ (v.K T β).pow κ) ≤ c * exc T.space (v.K T β)) : v.share T β Y A ≤ c * T.unit :=
  div_le_of_le_mul₀ (areas_nonneg β) (mul_nonneg p T.unit_pos.le) (by grw [h, excess_kernel_le₃, mul_assoc])

theorem share_of_le (l : Y ≤ A ⊔ (v.K T β).pow κ) : v.share T β Y A = 0 := by simp [share, l]

theorem share_sup_le (Y Y' A : Ω.Sub κ) : v.share T β (Y ⊔ Y') A ≤ v.share T β Y A + v.share T β Y' A := by
  have := areas_nonneg β; unfold share; grw [excess_sup_le₂, add_div]

variable {T}

theorem share_inf_le (a : On T.sitesᶜ A) (b : On T.sitesᶜ A') (Y) : v.share T β Y (A ⊓ A') ≤ v.share T β Y A + v.share T β Y A' := by
  have := areas_nonneg β; have := v.on_K T β
  unfold share; grw [inf_sup_pow (by sites) (by sites), excess_inf_le₂, add_div]

theorem share_le_add (a : On T.sitesᶜ A) (b : On T.sitesᶜ A') (l : Y ≤ T.space.pow κ) : v.share T β Y A' ≤ v.share T β Y A + exc A A' * T.unit := by
  have := areas_nonneg β; have := exc_nonneg A A'; have := T.unit_pos
  unfold share
  grw [excess_sup_pow_le_add_mul a b T.on_space (v.on_K T β) l, add_div, mul_div_assoc, div_le_of_le_mul₀ ‹_› this.le (v.excess_kernel_le₃ T β)]

theorem share_preimage {f : Ω.Map μ κ} (o : On T.sitesᶜ f.graph) (a : On T.sitesᶜ A) (Y) : v.share T β Y (f.preimage A) = v.share T β (f.image Y) A := by
  have := v.on_K T β
  unfold share
  rw [← preimage_sup_pow (by sites) (by sites), excess_preimage₃]

theorem share_move (g) : v.share (T.move g) β (perm g Y) (perm g A) = v.share T β Y A := by
  rw [share, share, ← (perm g).excess_hom_eq Y]; simp [K, kernels, -Emb.excess_hom_eq]

variable (T) in
def Sees (N : Ω.Sub Unit) (A R : Ω.Sub κ) (V e : ℝ) : Prop := ∀ Y, v.const Y → Y ≤ N.pow κ → exc Y R ≤ V * (v.share T β Y A + e)

variable {v β} in
theorem sees_iff {N V e} (p : 0 < areas β) : v.Sees T β N A A' V e ↔ Bounds v.const N (A ⊔ (v.K T β).pow κ) A' (V / areas β) (e * areas β) :=
  forall₃_congr fun Y _ _ => by rw [share, div_add' _ _ _ p.ne', mul_div_assoc', div_mul_eq_mul_div]

theorem on_kernels {L : J → Frame Ω G P} {U} (h : ∀ a, (L a).sites ⊆ U) (α) (φ : J → ι) : On U (v.kernels L α φ) :=
  Class.finsetSup _ fun a _ => On.mono (Frame.on_K ..) (h a)

variable (T) in
theorem thin_knots {L : J → Frame Ω G P} {U} (h : ∀ a, (L a).sites ⊆ U) (α φ) (p : 0 < ε) :
    ∃ A, On U A ∧ exc A (v.kernels L α φ) ≤ ε ∧ ∀ᶠ β in thins G ι, knots T L α φ ≤ A ⊔ v.K T β := by
  have t : Tendsto (fun δ => v.kernels L (fun a => (α a).lower δ) φ) (𝓝[>] 0) (𝓝 (v.kernels L α φ)) :=
    (Tendsto.finset_sup_nhds_apply fun a _ => Frame.tendsto_K_lower ..).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, n, d⟩ := ((Metric.tendsto_nhds.1 t ε p).and self_mem_nhdsWithin).exists
  refine ⟨_, v.on_kernels h .., (excess_le_dist₂ ..).trans n.le, ?_⟩
  filter_upwards [eventually_pi fun _ => eventually_all.2 fun a => (α a).thin_inGraphs d] with β i
  exact Finset.sup_le fun a k => (Frame.D_le_box _ _ (v.var (φ a)).pt (i (φ a) a)).trans ((sup_comm ..).trans_le
    (sup_le_sup (le_sup_of_le k inf_le_right) (le_sup_of_le (mem_univ (φ a)) inf_le_left)))

variable (m : ∀ i, T.frame i ∈ v.frames)
include m

theorem sees_star [DecidableEq ι] {L : J → Frame Ω G P} {α : J → Cell G} (φ : J → ι) (l : ∀ a, L a ∈ v.frames ∧ S.Fits (L a) (α a) ∧ α a ≠ 0)
    (d : ∀ a, Disjoint T.sites (L a).sites) (d' : Pairwise fun a b => Disjoint (L a).sites (L b).sites) {w p : ι → Width} {V : ι → ℝ} (e : 0 < ε)
    (hw : ∀ i, (T.frame i).width + ∑ a : {a // φ a = i}, (L a).width = w i) (hp : ∀ i, S.bound • ∑ a : {a // φ a = i}, (α a).peak = p i)
    (h : ∀ i, p i ≤ (T.frame i).width ∧ G.vol (w i + 2 * p i) < V i ∧ V i - ε * V i < G.vol (w i - p i)) :
    ∀ᶠ β in thins G ι, v.Sees T β (T.space ⊓ spaces L) (v.kernels L α φ) (knots T L α φ) (∏ i, V i) (Fintype.card ι * (4 * ε) * (T.unit * jets L α)) := by
  have s (i) : S.IsStar (T.frame i) (fun a : {a // φ a = i} => L a) (α ·) :=
    ⟨v.subset (m i), hp i ▸ (h i).1, fun a => (l a).2.1, fun a => (d a).mono_left (T.subset_sites i), d'.comp_of_injective Subtype.val_injective⟩
  have k (i) := bounds_star (v.var i) ((v.le i).frames (m i)) (s i) (fun a => (v.le i).frames (l a).1) (fun a => (l a).2.2) (hw i) (hp i) e (h i).2.1 (h i).2.2
  filter_upwards [eventually_pi fun i => (k i).2.2.and Cell.thin_ne_zero, thins_pos] with β b q
  refine (sees_iff q).2 fun Y y n => ?_
  have z (i) := area_pos.2 (b i).2
  let U (i) := ⋃ a : {a // φ a = i}, (L a).sites
  have o (i) : On (U i) (spaces fun a : {a // φ a = i} => L a) ∧ On (U i) (Stars.kernels (fun a : {a // φ a = i} => L a) (α ·) (v.var i).pt) :=
    ⟨Class.finsetInf _ fun a _ => On.mono (L a).on_space (Set.subset_iUnion_of_subset a le_rfl),
      Class.finsetSup _ fun a _ => On.mono ((L a).on_K ..) (Set.subset_iUnion_of_subset a le_rfl)⟩
  have off (i j) : Disjoint (T.frame i).sites (U j) := Set.disjoint_iUnion_right.2 fun a => (d a).mono_left (T.subset_sites i)
  have := Bounds.prod (A := ⊥) (k := fun i => (v.var i).const) (U := fun i => (T.frame i).sites ∪ U i)
    (fun i => by simp only [bot_sup_eq, pow_unit]; exact (b i).1) (fun i => (v.var i).rich)
    (fun i => (T.frame i).countable.union (Set.countable_iUnion fun a => (L a).countable))
    (fun i j n => ((T.disjoint n).union_right (off i j)).union_left ((off j i).symm.union_right
      (Set.disjoint_iUnion_left.2 fun a => Set.disjoint_iUnion_right.2 fun b => d' (by grind))))
    (fun i => ⟨Class.bot _, Class.inf _ (On.inl (Frame.on_space _)) (On.inr (o i).1), Class.sup _ (On.inl (Frame.on_K ..)) (On.inr (o i).2),
      Class.finsetSup _ fun a _ => On.mono (Frame.on_D ..) (Set.union_subset_union_right _ (Set.subset_iUnion_of_subset a le_rfl))⟩)
    (fun i j n => ⟨(v.le i).const (Class.inf _ (v.const_space (m j)) (Class.finsetInf _ fun a _ => v.const_space (l a).1)),
      Class.sup _ (v.rational n (m j) _) (Class.finsetSup _ fun a _ => v.rational n (l a).1 _),
      Class.finsetSup _ fun a _ => (v.le i).const (v.const_D (m j) (l a).1 ((s j).root a) (fits_root (s j) a) (l a).2.1)⟩)
    (fun i => ⟨(div_pos (k i).1 (z i)).le, by
      have := jets_nonneg (fun a : {a // φ a = i} => L a) (α ·)
      grw [excess_inf_sup_of_on_compl₂ (Frame.on_space _) (Frame.on_K ..) (On.compl (o i).1 (off i i)) (On.compl (o i).2 (off i i)), excess_kernels_eq_jets (s i) fun _ => le_rfl,
        Frame.excess_space_le₂], (k i).2.1.trans_eq (by have := z i; field_simp)⟩) (by positivity) (fun i => (v.le i).const y)
    (n.trans_eq (by rw [spaces, ← inf_fibres φ, Tuple.space, ← inf_inf]; rfl))
  simp only [bot_sup_eq, pow_unit, starRelations, prod_div_distrib] at this ⊢
  rw [sup_fibres φ fun i a => (T.frame i).D (L a) (α a), prod_mul_distrib, prod_mul_distrib] at this
  refine this.trans_eq ?_
  congr 2
  · rw [sup_comm, K, kernels, kernels, ← sup_fibres φ fun i a => (L a).K (v.var i).pt (α a), ← sup_sup]; rfl
  rw [jets, ← Fintype.prod_fiberwise φ]; simp only [Tuple.unit, areas, jets]; ring

theorem rk_le_share (p : 0 < ε) : ∀ᶠ β in thins G ι, ∀ Y, v.const Y → Y ≤ T.space → rk Y ≤ (∏ i, G.vol (T.frame i).width) * v.share T β Y ⊥ + ε := by
  classical
  obtain ⟨η, q, e⟩ := (((show Continuous fun η : ℝ => (∏ i, (1 + η) * G.vol (T.frame i).width) * (T.unit + Fintype.card ι * (4 * η) * T.unit) by
    fun_prop).tendsto 0).eventually_lt_const (u := (∏ i, G.vol (T.frame i).width) * T.unit + ε) (by simpa)).exists_gt
  have pos (i) := G.vol_pos (T.frame i).width_pos
  filter_upwards [v.sees_star m (L := Empty.elim) (α := Empty.elim) (w := fun i => (T.frame i).width) (p := 0)
    (V := fun i => (1 + η) * G.vol (T.frame i).width) Empty.elim nofun nofun nofun q (by simp) (by simp) fun i =>
    ⟨(T.frame i).width_pos.le, by simpa [pos], by simp only [Pi.zero_apply, sub_zero]; linarith [mul_pos q (mul_pos q (pos i))]⟩] with β s Y y l
  replace s : rk Y ≤ (∏ i, (1 + η) * G.vol (T.frame i).width) * (v.share T β Y ⊥ + Fintype.card ι * (4 * η) * T.unit) := by
    simpa [show knots T Empty.elim Empty.elim Empty.elim = ⊥ from rfl, kernels, jets] using s Y y (by simpa [spaces])
  have a := v.share_le T β (Y := Y) (A := ⊥) zero_le_one (by grw [l]; simp)
  have b : ∏ i, G.vol (T.frame i).width ≤ ∏ i, (1 + η) * G.vol (T.frame i).width := by gcongr with i; exacts [fun i _ => (pos i).le, by nlinarith [pos i]]
  nlinarith

theorem inf_knots {L : J → Frame Ω G P} {α φ C} (d : ∀ a, Disjoint T.sites (L a).sites) (c : v.const C) (k : v.const (knots T L α φ)) (o : On T.sitesᶜ C)
    (z : C ⊓ v.kernels L α φ = ⊥) : T.space ⊓ C ⊓ knots T L α φ = ⊥ := by
  refine rk_eq_zero.1 (le_antisymm (Jets.le_of_small (f := fun _ => rk (T.space ⊓ C ⊓ knots T L α φ))
    (g := fun ε => (∏ i, G.vol (T.frame i).width) * (ε * T.unit) + ε) fun ε p => ?_) (rk_nonneg _))
  obtain ⟨A, a, n, h⟩ := v.thin_knots T (fun a => (d a).subset_compl_left) α φ p
  obtain ⟨β, h, s⟩ := (h.and (v.rk_le_share m p)).exists
  have := T.unit_pos; have := prod_pos (s := univ) fun i _ => G.vol_pos (T.frame i).width_pos
  grw [s _ (Class.inf _ (Class.inf _ (T.const_space m) c) k) (by order), v.share_le_add β (Class.inf _ o a) (Class.bot _) (by simp [inf_assoc]),
    v.share_inf_le β o a, ← z, excess_inf_inf, n, v.share_of_le T β (le_sup_of_le_left (inf_le_of_left_le inf_le_right)),
    v.share_of_le T β (by simpa using inf_le_of_right_le h)]
  simp

variable [IsRich Ω]

theorem share_thin (a : v.field A) (o : On T.sitesᶜ A) (p : 0 < ε) : ∀ᶠ γ in thins G ι, ∀ᶠ β in thins G ι, ∀ Y, v.const Y → Y ≤ T.space.pow κ →
    v.share T γ Y A ≤ v.share T β Y A + Fintype.card ι * ε * T.unit := by
  replace o (i) : On (T.frame i).sitesᶜ A := On.mono o (by simpa using T.subset_sites i)
  filter_upwards [eventually_pi fun i => bounds_thin (v.var i) ((v.le i).frames (m i)) ⟨v.field_le i a, o i⟩ (mul_pos p (T.frame i).unit_pos),
    thins_pos] with γ h g
  filter_upwards [eventually_pi fun i => (h i).and Cell.thin_ne_zero, thins_pos] with β b q Y y l
  have z (i) := area_pos.2 (b i).2
  refine (div_le_iff₀' g).2 ((sees_iff q).2 (fun Y y l => ?_) Y y l)
  have := Bounds.prod (fun i => mul_assoc ε .. ▸ (b i).1) (fun i => (v.var i).rich) (fun i => (T.frame i).countable) T.disjoint
    (fun i => ⟨o i, Frame.on_space _, Frame.on_K .., Frame.on_K ..⟩)
    (fun i j n => ⟨(v.le i).const (v.const_space (m j)), v.rational n (m j) _, v.rational n (m j) _⟩)
    (fun i => ⟨div_nonneg (area_nonneg _) (z i).le, Frame.excess_space_le₂ .., (Frame.excess_space_le₂ ..).trans_eq (by have := z i; field_simp)⟩) p.le
    (fun i => (v.le i).const y) l
  rwa [prod_div_distrib, prod_mul_distrib, ← mul_assoc] at this

theorem sees_D {M : Frame Ω G P} {ψ E : Cell G} (j : ι) (n : M ∈ v.frames) (d : Disjoint T.sites M.sites) (f : S.Fits (T.frame j) ψ) (f' : S.Fits M ψ)
    (e : S.Fits (T.frame j) E) (z : E ≠ 0) (x : P) (p : 0 < ε) {V : ι → ℝ} (h : ∀ i, E.area ≤ V i ∧ G.vol (T.frame i).width < V i) :
    ∀ᶠ β in thins G ι, v.Sees T β T.space (M.K (v.var j).pt ψ) ((T.frame j).D M ψ ⊔ (T.frame j).K x E) (∏ i, V i) (Fintype.card ι * ε * T.unit) := by
  classical
  let at' (X : Ω.Sub Unit) (i) := if i = j then X else ⊥
  have sup (X) : univ.sup (at' X) = X := by simp [at', sup_ite, Finset.filter_eq' univ j]
  replace d (i) := d.mono_left (T.subset_sites i)
  have k (i) : ∀ᶠ β : Cell G in G.thin, Bounds (v.var i).const (T.frame i).space (at' (M.K (v.var j).pt ψ) i ⊔ (T.frame i).K (v.var i).pt β)
      (at' ((T.frame j).D M ψ ⊔ (T.frame j).K (v.var j).pt E) i) (V i / β.area) (ε * ((T.frame i).unit * β.area)) := by
    by_cases q : i = j <;> simp only [at', q, ↓reduceIte, bot_sup_eq]
    · filter_upwards [bounds_jets _ ((v.le j).frames (m j)) e z (A := M.K (v.var j).pt ψ) ⟨v.field_le j (v.field_K j n ψ), On.compl (M.on_K ..) (d j)⟩
        (mul_pos p (T.frame j).unit_pos)] with β b Y y l
      rw [pow_unit, (v.var j).jets_K ((v.le j).frames (m j)) e ((v.le j).frames n) (d j) f f'] at b
      have := β.area_nonneg; have := (T.frame j).unit_pos; have := exc_nonneg Y (M.K (v.var j).pt ψ ⊔ (T.frame j).K (v.var j).pt β)
      grw [b Y y l, (h j).1, mul_assoc]
    exact bounds_bot _ ((v.le i).frames (m i)) p (h i).2
  filter_upwards [eventually_pi fun i => (k i).and Cell.thin_ne_zero, thins_pos] with β b q
  refine (sees_iff q).2 fun Y y l => ?_
  have z (i) := area_pos.2 (b i).2
  have mem {C : Class Ω} {X i} (h : i = j → C X) : C (at' X i) := by by_cases q : i = j <;> simp_all [at']
  have := Bounds.prod (A := ⊥) (k := fun i => (v.var i).const) (U := fun i => (T.frame i).sites ∪ ⋃ _ : i = j, M.sites)
    (fun i => by simp only [bot_sup_eq, pow_unit]; exact (b i).1) (fun i => (v.var i).rich)
    (fun i => (T.frame i).countable.union (Set.countable_iUnion fun _ => M.countable))
    (fun i k n => by simp [T.disjoint n, d, (d _).symm]; grind)
    (fun i => ⟨Class.bot _, On.inl (Frame.on_space _), Class.sup _ (mem fun q => by simpa [q] using On.inr (M.on_K ..)) (On.inl (Frame.on_K ..)),
      mem fun q => by simpa [q] using Class.sup _ (Frame.on_D ..) (On.inl (Frame.on_K ..))⟩)
    (fun i k c => ⟨(v.le i).const (v.const_space (m k)), Class.sup _ (mem fun q : k = j => v.rational (q ▸ c) n _) (v.rational c (m k) _), 
      mem fun q : k = j => Class.sup _ ((v.le i).const (v.const_D (m j) n (d j) f f')) (v.rational (q ▸ c) (m j) _)⟩)
    (fun i => by
      have := z i; have := (T.frame i).unit_pos
      refine ⟨div_nonneg (E.area_nonneg.trans (h i).1) (z i).le, by grw [← le_sup_right, Frame.excess_space_le₂],
        le_of_le_of_eq (b := (T.frame i).unit * V i) ?_ (by field_simp)⟩
      by_cases q : i = j
      · subst q; grw [show at' _ i = _ from ite_eq_left rfl, ← le_sup_right, Frame.excess_space_le₂, (h i).1]
      grw [excess_le_rk₂, Frame.rk_space, (h i).2]) p.le (fun i => (v.le i).const y) l
  rw [sup, ← Pi.sup_def, sup_sup, sup, prod_div_distrib, prod_mul_distrib, ← mul_assoc] at this
  simp only [bot_sup_eq, pow_unit] at this ⊢
  exact (excess_diagonal_sup_kernel_le _ ((v.le j).frames (m j)) ((v.le j).frames n) (d j) f f' e x ((v.le j).const y)).trans this

theorem share_slide {M : Tuple Ω G P ι} {U : ι → Set Site} (n : ∀ i, M.frame i ∈ v.frames) (d : Disjoint T.sites M.sites)
    (u : ∀ i, (T.frame i).sites ∪ (M.frame i).sites ⊆ U i ∧ (U i).Countable ∧ On (U i)ᶜ A) (d' : Pairwise fun i j => Disjoint (U i) (U j)) (a : v.field A)
    (p : 0 < ε) : ∃ᶠ E in thins G ι, ∀ᶠ β in thins G ι, ∀ᶠ γ in thins G ι, ∀ C : ι → Ω.Sub Unit,
      (∀ i, v.const (C i) ∧ On (U i \ (M.frame i).sites) (C i) ∧ C i ≤ (T.frame i).space ∧ C i ⊓ (T.frame i).K (v.var i).pt (β i).star = ⊥) →
        Bounds v.const (M.space ⊓ univ.inf C) (A ⊔ (v.K M β ⊔ v.K T γ).pow κ) (A ⊔ (v.K M E).pow κ) (2 ^ Fintype.card ι * areas E / areas γ)
          (Fintype.card ι * (4 * ε) * (M.unit * areas β * (T.unit * areas γ))) := by
  refine frequently_iff.2 fun k => ?_
  obtain ⟨I, t, k, s⟩ := mem_pi'.1 k
  choose E e h using fun i => frequently_iff.1 (bounds_slide (v.var i) ((v.le i).frames (m i)) ((v.le i).frames (n i))
    (d.mono (T.subset_sites i) (M.subset_sites i)) (u i).1 (u i).2.1 (v.field_le i a) (u i).2.2 p) (k i)
  refine ⟨E, s fun i _ => e i, ?_⟩
  filter_upwards [eventually_pi h] with β h
  filter_upwards [eventually_pi fun i => (h i).and Cell.thin_ne_zero] with γ h C c Y y l
  have z (i) := area_pos.2 (h i).2
  have ot {i} {X : Ω.Sub Unit} (o : On (T.frame i).sites X) := On.mono (On.inl o) (u i).1
  have om {i} {X : Ω.Sub Unit} (o : On (M.frame i).sites X) := On.mono (On.inr o) (u i).1
  have := Bounds.prod (fun i => (h i).1 _ ((v.le i).const (c i).1) (c i).2.1 (c i).2.2.1 (c i).2.2.2) (fun i => (v.var i).rich) (fun i => (u i).2.1) d'
    (fun i => ⟨(u i).2.2, Class.inf _ (om (Frame.on_space _)) (On.mono (c i).2.1 Set.sdiff_subset), Class.sup _ (om (Frame.on_K ..)) (ot (Frame.on_K ..)),
      om (Frame.on_K ..)⟩)
    (fun i j k => ⟨(v.le i).const (Class.inf _ (v.const_space (n j)) (c j).1), Class.sup _ (v.rational k (n j) _) (v.rational k (m j) _), v.rational k (n j) _⟩)
    (fun i => by
      have := z i; have := (M.frame i).unit_pos; have := (E i).area_nonneg; have := (β i).area_nonneg; have := rk_nonneg (C i)
      have j := d.symm.mono (M.subset_sites i) (T.subset_sites i)
      have r : rk (C i) ≤ (T.frame i).unit * (β i).area := by
        grw [← (β i).area_star, ← Frame.excess_space_le₂ _ (v.var i).pt, ← (c i).2.2.1, excess_eq_rank_sub_rank_inf₂, (c i).2.2.2, rk_bot, sub_zero]
      refine ⟨by positivity, ?_, ?_⟩
      · grw [(c i).2.2.1, excess_inf_sup_of_on_compl₂ (Frame.on_space _) (Frame.on_K ..) (On.compl (Frame.on_space _) j) (On.compl (Frame.on_K ..) j),
          Frame.excess_space_le₂, Frame.excess_space_le₂]; simp
      grw [← sup_bot_eq (Frame.K ..), excess_inf_sup_of_on_compl₂ (Frame.on_space _) (Frame.on_K ..) (On.mono (c i).2.1 fun _ h => h.2) (by simp), excess_bot₂,
        Frame.excess_space_le₂, r]
      field_simp; linarith [show 0 ≤ (E i).area * (T.frame i).unit * (β i).area by have := (T.frame i).unit_pos; positivity])
    (by positivity) (fun i => (v.le i).const y) (by rwa [← Pi.inf_def, inf_inf])
  simp only [prod_div_distrib, prod_mul_distrib, prod_const, card_univ] at this
  rwa [← Pi.sup_def, sup_sup] at this

end Vars
end SteinbergForms.Twigs
