import Gln.GaussianModel.RationalPoints.Construction.Family.Basic
import Gln.GaussianModel.RationalPoints.Construction.Family.Rank.Sections

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Filter Topology
variable {k : Type} [Field k] [Ground k] {X : Type} [Variety k X] {S : Set X} {f : X → ℝ} {r t : ℝ}

variable (X) in
def outside : Filter X := comk (¬ZDense ·) (fun h => by simpa using h.nonempty) (fun _ n _ l h => n (h.mono l)) fun s n t n' h => by
  simp only [ZDense, not_forall] at n
  obtain ⟨d, f, a, z, p, n⟩ := n
  exact n' ((h.inter a n).mono fun q m => m.1.resolve_left fun i => m.2 (z q i))

theorem frequently_outside {P : X → Prop} : (∃ᶠ p in outside X, P p) ↔ ZDense {p | P p} := by
  simp [Filter.Frequently, Filter.Eventually, outside, Set.compl_ofPred]

theorem general_le_outside : general X ≤ outside X := fun s h => by_contra fun n =>
  (mem_comk.1 h) (zDense_of_frequently (P := (· ∉ s)) (not_eventually.1 n))

theorem ZDense.exists_countable (h : ZDense S) : ∃ D ⊆ S, D.Countable ∧ ZDense D := by
  classical
  have (d : Idx X →₀ ℕ) : ∃ T : Finset S, ∀ f, IsForm d f → (∀ q ∈ T, f q = 0) → ∀ q ∈ S, f q = 0 := by
    let K (T : Finset S) : Submodule k (Points.forms d) := ⨅ q ∈ T, LinearMap.ker (.proj q.1 ∘ₗ (Points.forms d).subtype)
    have mem (T f) : f ∈ K T ↔ ∀ q ∈ T, f.1 q = 0 := by simp [K]
    obtain ⟨_, ⟨T, rfl⟩, m⟩ := IsArtinian.set_has_minimal (Set.range K) (Set.range_nonempty K)
    refine ⟨T, fun f a z q s => ?_⟩
    have e : K (insert ⟨q, s⟩ T) = K T := eq_of_le_of_not_lt (biInf_mono (by simp +contextual)) (m _ ⟨_, rfl⟩)
    exact (mem _ _).1 (e.ge ((mem T ⟨f, a⟩).2 z)) ⟨q, s⟩ (by simp)
  choose T z using this
  exact ⟨⋃ d, Subtype.val '' (T d : Set S), by simp, Set.countable_iUnion fun d => (T d).countable_toSet.image _,
    fun d f a o => h a (z d f a fun q m => o q (Set.mem_iUnion.2 ⟨d, q, m, rfl⟩))⟩

theorem swap_general {β : Type*} {l l' : Filter β} [CountableInterFilter l] [l'.IsCountablyGenerated] {P : β → X → Prop} (s : S ∈ general X)
    (h : ∀ᶠ p in general X, ∀ᶠ g in l ⊓ l', P g p) [Uncountable k] : ∀ᶠ g in l ⊓ l', ∃ᶠ p in outside X ⊓ 𝓟 S, P g p := by
  obtain ⟨u, b⟩ := l'.exists_antitone_basis
  obtain ⟨n, d⟩ : ∃ n, ∃ᶠ p in general X, ∀ᶠ g in l, g ∈ u n → P g p := by
    by_contra o
    obtain ⟨p, o, h⟩ := ((eventually_countable_forall.2 fun n => not_frequently.1 (not_exists.1 o n)).and h).exists
    obtain ⟨a, ha, t, ht, h⟩ := eventually_inf.1 h
    obtain ⟨n, i⟩ := b.mem_iff.1 ht
    exact o n (mem_of_superset ha fun g m m' => h g ⟨m, i m'⟩)
  obtain ⟨D, i, c, d⟩ := (zDense_of_frequently (d.and_eventually s)).exists_countable
  filter_upwards [mem_inf_of_left ((eventually_countable_ball c).2 fun p m => (i m).1), mem_inf_of_right (b.mem n)] with g h m
  exact frequently_inf_principal.2 (frequently_outside.2 (d.mono fun p o => ⟨(i o).2, h p o m⟩))

theorem le_general_of_frequently (s : S ∈ general X) (h : ∃ r, Tendsto f (outside X ⊓ 𝓟 S) (𝓝 r)) (l : ∃ᶠ p in outside X ⊓ 𝓟 S, f p ≤ t) :
    ∀ᶠ p in general X, f p ≤ t := by
  obtain ⟨r, h⟩ := h
  have l : r ≤ t := isClosed_Iic.mem_of_frequently_of_tendsto l h
  have (q : ℚ) : ∀ᶠ p in general X, t < q → f p ≤ q := eventually_imp_distrib_left.2 fun o =>
    (h.mono_left (le_inf general_le_outside (le_principal_iff.2 s))).eventually (ge_mem_nhds (l.trans_lt o))
  exact (eventually_countable_forall.2 this).mono fun _ => le_of_forall_lt_rat_imp_le

variable [Uncountable k] {L : Lin} [Ranked L] [Module k L.M] [Linear k L] {ι κ : Type} [Finite ι] [Finite κ] {F G : X → L.Sub ι} {l : Filter X}

theorem IsFamily.of_tendsto {β : Type*} [Countable β] {l : Filter β} [l.NeBot] {G : β → X → L.Sub ι} (h : ∀ i, IsFamily (G i))
    (t : ∀ᶠ p in general X, Tendsto (G · p) l (𝓝 (F p))) : IsFamily F := .of_near fun ε pos => by
  have (i j : β) : ∃ r, ∀ᶠ p in general X, dist (G i p) (G j p) = r :=
    ⟨_, by filter_upwards [((h i).sup (h j)).rk_eq, ((h i).inf (h j)).rk_eq] with p a b; rw [dist_eq_rk, a, b]⟩
  choose r e using this
  have e := t.and (eventually_countable_forall.2 fun i => eventually_countable_forall.2 (e i))
  obtain ⟨q, tq, eq⟩ := e.exists
  obtain ⟨j, o⟩ := (Metric.tendsto_nhds.1 tq ε pos).exists
  refine ⟨_, h j, e.mono fun p ⟨tp, ep⟩ => ?_⟩
  rw [tendsto_nhds_unique (tp.dist (tendsto_const_nhds (x := G j p))) (by simpa only [ep, eq] using tq.dist (tendsto_const_nhds (x := G j q))), dist_comm]
  exact o.le

theorem Rational.tendsto_outside {A : X → Matrix ι κ k} (a : Rational A) (N : L.Sub κ) :
    Tendsto (fun p => rk (N.scalarMap₂ (A p))) (outside X) (𝓝 (generalFibreRank fun p => N.scalarMap₂ (A p))) := by
  have g := ((IsFamily.const N).isFamily_scalarMap a).rk_eq
  obtain ⟨p, e, r⟩ := (g.and a).exists
  have reg : ∀ᶠ q in outside X, ∀ i j, RegularAt (A · i j) q := eventually_all.2 fun i => eventually_all.2 fun j => by_contra fun n =>
    let ⟨_, _, b, z, c⟩ := r i j; ((frequently_outside.1 (not_eventually.1 n)).inter b z).nonempty.elim fun _ h => h.1 ⟨_, _, b, h.2, c⟩
  refine tendsto_order.2 ⟨fun b l => by_contra fun n => ?_, fun b l => reg.mono fun q r => ?_⟩
  · exact l.not_ge (e ▸ (frequently_outside.1 (not_eventually.1 n)).rk_le r fun _ => le_of_not_gt)
  · exact let ⟨_, h, e⟩ := ((rk_le_general r N).and g).exists; (h.trans e.le).trans_lt l

def FamilyOn (l : Filter X) (F : X → L.Sub ι) : Prop := ∀ ε > 0, ∃ (κ : Type) (_ : Finite κ) (N : L.Sub κ) (A : X → Matrix ι κ k),
  Rational A ∧ ∀ᶠ q in l, dist (F q) (N.scalarMap₂ (A q)) ≤ ε

theorem IsFamily.familyOn (h : IsFamily F) (P : Class L) [P.HasScalars k] (m : ∀ᶠ p in general X, P (F p)) :
    ∀ᶠ S in (general X).smallSets, ∀ (φ : PartialRankEmbedding P L) [φ.KeepsScalars k], FamilyOn (outside X ⊓ 𝓟 S) fun p => φ (F p) := by
  choose κ _ N A n a d using fun i : ℕ => h.exists_mem m (Nat.one_div_pos_of_nat (n := i))
  filter_upwards [eventually_smallSets_forall.2 (eventually_countable_forall.2 d), eventually_smallSets_forall.2 m] with S d m φ _ ε pos
  obtain ⟨i, o⟩ := exists_nat_one_div_lt pos
  refine ⟨_, inferInstance, φ (N i), _, a i, mem_inf_of_right fun p s => le_trans ?_ ((d p s i).trans o.le)⟩
  rw [← φ.map_scalarMap_of_class _ (n i), φ.dist_eq (m p s) (P.kmap (n i))]

namespace FamilyOn

protected theorem const (N : L.Sub ι) : FamilyOn l fun _ => N := fun _ pos => by
  classical exact ⟨ι, ‹_›, N, fun _ => 1, .of_forall fun _ _ _ => .const _, by simp [pos.le]⟩

protected theorem prod {G : X → L.Sub κ} (h : FamilyOn l F) (h' : FamilyOn l G) : FamilyOn l fun p => (F p).prod (G p) := fun ε pos => by
  obtain ⟨μ, _, N, A, a, d⟩ := h _ (half_pos pos)
  obtain ⟨ν, _, N', B, b, d'⟩ := h' _ (half_pos pos)
  refine ⟨_, inferInstance, N.prod N', fun p => .fromBlocks (A p) 0 0 (B p), ?_, ?_⟩
  · filter_upwards [a, b] with p a b; simp [a, b, RegularAt.const]
  filter_upwards [d, d'] with p d d'
  have : (N.prod N').scalarMap₂ (.fromBlocks (A p) 0 0 (B p)) = (N.scalarMap₂ (A p)).prod (N'.scalarMap₂ (B p)) := by
    have := Fintype.ofFinite μ; have := Fintype.ofFinite ν
    ext x; simp only [mem_scalarMap, Lin.Sub.mem_prod]; constructor
    · rintro ⟨y, ⟨m, n⟩, rfl⟩; exact ⟨⟨_, m, by simp [act_eq]⟩, _, n, by simp [act_eq]⟩
    · rintro ⟨⟨y, m, e⟩, z, n, e'⟩; exact ⟨Sum.elim y z, ⟨m, n⟩, by simpa [funext_iff, act_eq] using And.intro e e'⟩
  rw [this, dist_prod]; linarith

protected theorem map (h : FamilyOn l F) (f : Mat ι κ) : FamilyOn l fun p => (F p).map f := fun ε pos => by
  obtain ⟨μ, _, N, A, a, d⟩ := h _ pos
  have := Fintype.ofFinite ι
  let g : Matrix κ ι k := .of fun a i => f.row a i
  have e (Y : L.Sub ι) : Y.scalarMap₂ g = Y.map f := by
    have (x : ι → L.M) : act g x = f.app x := by
      ext; simp [act_apply, g, Mat.app, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Int.cast_smul_eq_zsmul]
    ext; simp [this]
  refine ⟨μ, ‹_›, N, fun p => g * A p, Eventually.mono a fun p a i j => .sum _ fun _ _ => .mul (.const _) (a ..), d.mono fun p d => ?_⟩
  rw [← scalarMap_scalarMap, e]; exact (dist_map_le ..).trans d

protected theorem sup (h : FamilyOn l F) (h' : FamilyOn l G) : FamilyOn l fun p => F p ⊔ G p := by
  simpa only [Lin.Sub.sup_eq_map] using (h.prod h').map _

theorem tendsto_rk (s : S ∈ general X) (h : FamilyOn (outside X ⊓ 𝓟 S) F) : Tendsto (fun p => rk (F p)) (outside X ⊓ 𝓟 S) (𝓝 (generalFibreRank F)) := by
  have le : general X ≤ outside X ⊓ 𝓟 S := le_inf general_le_outside (le_principal_iff.2 s)
  have f : IsFamily F := fun ε pos => let ⟨κ, _, N, A, a, d⟩ := h ε pos; ⟨κ, ‹_›, N, A, a, le d⟩
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨μ, _, N, A, a, d⟩ := h (ε / 3) (by positivity)
  have t := a.tendsto_outside N
  obtain ⟨q, e, e', dq⟩ := (f.rk_eq.and (((IsFamily.const N).isFamily_scalarMap a).rk_eq.and (le d))).exists
  filter_upwards [d, mem_inf_of_left (Metric.tendsto_nhds.1 t (ε / 3) (by positivity))] with p dp o
  replace dp := (abs_rk_sub_le ..).trans dp; replace dq := (abs_rk_sub_le ..).trans dq
  simp only [Real.dist_eq, Set.mem_ofPred_eq, abs_le, abs_lt] at *; constructor <;> linarith

end FamilyOn

def FormulaOn (S : Set X) (F : X → L.Sub ι) : Prop := ∃ (κ μ : Type) (_ : Finite κ) (_ : Finite μ) (H : X → L.Sub κ) (f : Mat μ κ) (g : Mat μ ι),
  FamilyOn (outside X ⊓ 𝓟 S) H ∧ F = fun p => ((H p).comap f).map g

theorem FamilyOn.formulaOn (h : FamilyOn (outside X ⊓ 𝓟 S) F) : FormulaOn S F := ⟨ι, ι, ‹_›, ‹_›, F, 1, 1, h, by simp⟩

namespace FormulaOn

protected theorem const (N : L.Sub ι) : FormulaOn S fun _ => N := (FamilyOn.const N).formulaOn

protected theorem sup (h : FormulaOn S F) (h' : FormulaOn S G) : FormulaOn S fun p => F p ⊔ G p := by
  obtain ⟨κ, μ, _, _, H, f, g, o, rfl⟩ := h
  obtain ⟨κ', μ', _, _, H', f', g', o', rfl⟩ := h'
  refine ⟨_, μ ⊕ μ', inferInstance, inferInstance, _, .pair (f.comp .fst) (f'.comp .snd), g.comp .fst + g'.comp .snd, o.prod o', ?_⟩
  ext p x; simp only [Lin.Sub.mem_sup, Lin.Sub.mem_map]; constructor
  · rintro ⟨_, ⟨a, m, rfl⟩, _, ⟨b, n, rfl⟩, rfl⟩; exact ⟨Sum.elim a b, by simpa using And.intro m n⟩
  · rintro ⟨a, m, rfl⟩; simp at m; exact ⟨_, ⟨_, m.1, rfl⟩, _, ⟨_, m.2, rfl⟩, by simp⟩

protected theorem inf (h : FormulaOn S F) (h' : FormulaOn S G) : FormulaOn S fun p => F p ⊓ G p := by
  obtain ⟨κ, μ, _, _, H, f, g, o, rfl⟩ := h
  obtain ⟨κ', μ', _, _, H', f', g', o', rfl⟩ := h'
  refine ⟨_, μ ⊕ μ', inferInstance, inferInstance, _, .pair (.pair (f.comp .fst) (f'.comp .snd)) (g'.comp .snd - g.comp .fst), g.comp .fst,
    (o.prod o').prod (.const ⊥), ?_⟩
  ext p x; simp only [Lin.Sub.mem_inf, Lin.Sub.mem_map]; constructor
  · rintro ⟨⟨a, m, rfl⟩, b, n, e⟩; exact ⟨Sum.elim a b, by simpa [e, funext_iff] using And.intro m n⟩
  · rintro ⟨a, m, rfl⟩; simp [funext_iff, sub_eq_zero] at m; exact ⟨⟨_, m.1.1, by simp⟩, _, m.1.2, by simpa [funext_iff] using m.2⟩

theorem finsetInf {β : Type*} {G : β → X → L.Sub ι} (h : ∀ j, FormulaOn S (G j)) (t : Finset β) : FormulaOn S fun p => t.inf (G · p) := by
  induction t using Finset.cons_induction with
  | empty => exact .const ⊤
  | cons j t _ ih => simpa only [Finset.inf_cons] using (h j).inf ih

theorem tendsto_rk (s : S ∈ general X) (h : FormulaOn S F) : ∃ r, Tendsto (fun p => rk (F p)) (outside X ⊓ 𝓟 S) (𝓝 r) := by
  obtain ⟨κ, μ, _, _, H, f, g, o, rfl⟩ := h
  have key {κ : Type} [Finite κ] {H : X → L.Sub κ} (o : FamilyOn (outside X ⊓ 𝓟 S) H) (f : Mat μ κ) :
      ∃ r, Tendsto (fun p => rk ((H p).comap f)) (outside X ⊓ 𝓟 S) (𝓝 r) := by
    simp only [rk_comap]; exact ⟨_, ((((FamilyOn.const _).sup o).tendsto_rk s).sub (o.tendsto_rk s)).const_sub _⟩
  refine ⟨_, ((key o f).choose_spec.sub (key (o.prod (.const ⊥)) (.pair f g)).choose_spec).congr fun p => ?_⟩
  rw [← rk_exact g ((H p).comap f), show ((H p).prod ⊥).comap (.pair f g) = (H p).comap f ⊓ ker g by ext; simp]; ring

theorem tendsto_excess₂ (s : S ∈ general X) (h : FormulaOn S F) (h' : FormulaOn S G) : ∃ r, Tendsto (fun p => exc (F p) (G p)) (outside X ⊓ 𝓟 S) (𝓝 r) :=
  ⟨_, ((h.sup h').tendsto_rk s).choose_spec.sub (h'.tendsto_rk s).choose_spec⟩

end FormulaOn

theorem IsFamily.formulaOn (h : IsFamily F) : ∀ᶠ S in (general X).smallSets, FormulaOn S F :=
  have : (PartialRankEmbedding.id (⊤ : Class L)).KeepsScalars k := inferInstanceAs ((PHom.id _).KeepsScalars k)
  (h.familyOn ⊤ (.of_forall fun _ => trivial)).mono fun _ o => (o (.id _)).formulaOn

end GaussianFoundations.Points.Construction
