import Gln.GaussianModel.RankTwo.Descent.Modules.FlatSubspaces
import Gln.GaussianModel.Foundations.Ultralimits.Diagonal

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
variable {I : Type} (l : Filter I) (L : I → Lin) [∀ i, Sited (L i)] (k : Lin) [Sited k] {k' : Lin} [Sited k'] {ι κ : Type} [Finite ι] [Finite κ]

structure Prelimit where
  Rep {ι : Type} [Finite ι] : k.Sub ι → (∀ i, (L i).Sub ι) → Prop
  top {ι : Type} [Finite ι] : Rep (⊤ : k.Sub ι) fun _ => ⊤
  inf {ι : Type} [Finite ι] {X Y : k.Sub ι} {x y} : Rep X x → Rep Y y → Rep (X ⊓ Y) fun i => x i ⊓ y i
  map {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) {X x} : Rep X x → Rep (X.map m) fun i => (x i).map m
  comap {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) {X x} : Rep X x → Rep (X.comap m) fun i => (x i).comap m
  perm {ι : Type} [Finite ι] (g) {X : k.Sub ι} {x} : Rep X x → Rep (perm g X) fun i => perm g (x i)
  rk {ι : Type} [Finite ι] {X : k.Sub ι} {x} : Rep X x → Tendsto (fun i => rk (x i)) l (𝓝 (rk X))

structure Limit extends Prelimit l L k where
  congr {ι : Type} [Finite ι] {X : k.Sub ι} {x y} : Rep X x → Tendsto (fun i => dist (x i) (y i)) l (𝓝 0) → Rep X y
  exists_rep {ι : Type} [Finite ι] (X : k.Sub ι) : ∃ x, HasLim x ∧ Rep X x
  exists_flat (X : k.Sub Unit) : ∃ x, HasLim x ∧ Rep X x ∧ ∀ i, Flat (x i)

variable {l L k}

namespace Prelimit
variable (V : Prelimit l L k) {X Y : k.Sub ι} {x y : ∀ i, (L i).Sub ι}

theorem bot : V.Rep (⊥ : k.Sub ι) fun _ => ⊥ := by convert V.map (0 : Mat ι ι) V.top <;> ext <;> simp [eq_comm]

theorem prod {Y : k.Sub κ} {y} (h : V.Rep X x) (h' : V.Rep Y y) : V.Rep (X.prod Y) fun i => (x i).prod (y i) := V.inf (V.comap _ h) (V.comap _ h')

theorem sup (h : V.Rep X x) (h' : V.Rep Y y) : V.Rep (X ⊔ Y) fun i => x i ⊔ y i := by
  simpa only [Lin.Sub.sup_eq_map] using V.map _ (V.prod h h')

theorem inter {α : Type} [Finite α] {X : α → k.Sub ι} {x : α → ∀ i, (L i).Sub ι} (h : ∀ a, V.Rep (X a) (x a)) :
    V.Rep (.inter X) fun i => .inter (x · i) := by
  unfold Lin.Sub.inter
  induction @Finset.univ α (.ofFinite α) using Finset.cons_induction with
  | empty => exact V.top
  | cons a s _ ih => simpa only [Finset.inf_cons] using V.inf (h a) ih

theorem pow {X : k.Sub Unit} {x} (ι : Type) [Finite ι] (h : V.Rep X x) : V.Rep (X.pow ι) fun i => (x i).pow ι := V.inter fun _ => V.comap _ h

theorem relImage {R : k.Sub (ι ⊕ κ)} {r} (h : V.Rep R r) (h' : V.Rep X x) : V.Rep (R.relImage X) fun i => (r i).relImage (x i) :=
  V.map _ (V.inf (V.comap _ h') h)

theorem relPreimage {R : k.Sub (κ ⊕ ι)} {r} (h : V.Rep R r) (h' : V.Rep X x) : V.Rep (R.relPreimage X) fun i => (r i).relPreimage (x i) :=
  V.map _ (V.inf (V.comap _ h') h)

theorem relComp {α : Type} [Finite α] {R : k.Sub (ι ⊕ κ)} {S : k.Sub (α ⊕ ι)} {r s} (h : V.Rep R r) (h' : V.Rep S s) :
    V.Rep (R.relComp S) fun i => (r i).relComp (s i) := V.map _ (V.inf (V.comap _ h') (V.comap _ (V.comap _ h)))

theorem exc (h : V.Rep X x) (h' : V.Rep Y y) : Tendsto (fun i => exc (x i) (y i)) l (𝓝 (exc X Y)) := (V.rk (V.sup h h')).sub (V.rk h')

theorem dist (h : V.Rep X x) (h' : V.Rep Y y) : Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist X Y)) := (V.exc h h').add (V.exc h' h)

end Prelimit

theorem exists_perm_seq {X : k.Sub ι} {T : Set Site} (c : T.Countable) (o : On Tᶜ X) (x : ∀ i, (L i).Sub κ) [HasLim x] :
    ∃ (g : _) (R : Set Site), perm g X = X ∧ R.Countable ∧ Disjoint T R ∧ ∀ i, On R (perm g (x i)) := by
  obtain ⟨⟨S, d, s, o⟩, R, r, a⟩ := And.intro (On.exists_countable o) (HasLim.exists_on x)
  obtain ⟨g, e, d⟩ := exists_perm_disjoint s r c (Set.subset_compl_iff_disjoint_left.1 d)
  exact ⟨g, _, On.fixed o e, r.image g, d, fun i => On.image (a i) g⟩

namespace Limit
variable (V : Limit l L k) {X : k.Sub ι} {x y N : ∀ i, (L i).Sub ι} {T : Set Site}

theorem exists_off (c : T.Countable) (o : On Tᶜ X) : ∃ (x : _) (R : Set Site), V.Rep X x ∧ R.Countable ∧ Disjoint T R ∧ ∀ i, On R (x i) := by
  obtain ⟨x, _, h⟩ := V.exists_rep X
  obtain ⟨g, R, e, r⟩ := exists_perm_seq c o x
  exact ⟨_, R, e ▸ V.perm g h, r⟩

theorem exists_flat_off {X : k.Sub Unit} (c : T.Countable) (o : On Tᶜ X) :
    ∃ (x : _) (R : Set Site), V.Rep X x ∧ (∀ i, Flat (x i)) ∧ R.Countable ∧ Disjoint T R ∧ ∀ i, On R (x i) := by
  obtain ⟨x, _, h, q⟩ := V.exists_flat X
  obtain ⟨g, R, e, r⟩ := exists_perm_seq c o x
  exact ⟨_, R, e ▸ V.perm g h, fun i => (q i).perm g, r⟩

theorem inf_of_le (h : V.Rep X x) (h' : V.Rep X y) (le : ∀ i, y i ≤ N i) : V.Rep X fun i => x i ⊓ N i :=
  V.congr h' (squeeze_zero (fun _ => dist_nonneg) (fun i => by simpa [le i] using dist_inf_inf (y i) (N i) (x i) (N i)) (by simpa using V.dist h' h))

@[simps] def restrict (σ : SitedFieldEmbedding k' k) : Limit l L k' where
  Rep X := V.Rep (σ X)
  top := by simpa using @V.top
  inf h h' := by simpa using V.inf h h'
  map m _ _ h := by simpa using V.map m h
  comap m _ _ h := by simpa using V.comap m h
  perm g _ _ h := by simpa using V.perm g h
  rk h := by simpa using V.rk h
  congr := V.congr
  exists_rep _ := V.exists_rep _
  exists_flat _ := V.exists_flat _

end Limit

variable {P : I → Type} (l) (w : ∀ i, Weight (P i))

def inMean : Filter (Σ i, P i) := comk (fun s => Tendsto (fun i => (w i).prob {z | ⟨i, z⟩ ∈ s}) l (𝓝 0)) (by simpa using tendsto_const_nhds)
  (fun t h s le => squeeze_zero (by simp) (fun i => (w i).prob_mono (t := {z | ⟨i, z⟩ ∈ t}) fun _ m => le m) h)
  fun s a t b => squeeze_zero (by simp) (fun i => (w i).prob_union_le {z | ⟨i, z⟩ ∈ s} {z | ⟨i, z⟩ ∈ t}) (by simpa using a.add b)

variable {l w}

theorem eventually_inMean {p : (Σ i, P i) → Prop} : (∀ᶠ x in inMean l w, p x) ↔ Tendsto (fun i => (w i).prob {z | ¬p ⟨i, z⟩}) l (𝓝 0) := .rfl

theorem tendsto_fst_inMean : Tendsto Sigma.fst (inMean l w) l := fun _ m =>
  eventually_inMean.2 (tendsto_const_nhds.congr' (mem_of_superset m fun i m => by simp [m]))

instance [Unbounded l] : Unbounded (inMean l w) := .of_tendsto tendsto_fst_inMean

variable {f : (Σ i, P i) → ℝ} {c : ℝ}

theorem tendsto_inMean (h : Tendsto (fun i => w i fun z => |f ⟨i, z⟩ - c|) l (𝓝 0)) (b : Bdd f := by fun_prop) : Tendsto f (inMean l w) (𝓝 c) :=
  Metric.tendsto_nhds.2 fun ε e => eventually_inMean.2 <| squeeze_zero (by simp)
    (fun i => by simpa [Real.dist_eq] using (w i).prob_ge_le (fun z => abs_nonneg (f ⟨i, z⟩ - c)) e) (by simpa using h.div_const ε)

theorem tendsto_mean [∀ i, (w i).IsMean] (h : Tendsto f (inMean l w) (𝓝 c)) (b : Bdd f := by fun_prop) :
    Tendsto (fun i => w i fun z => f ⟨i, z⟩) l (𝓝 c) := by
  obtain ⟨C, u⟩ := b.sub (.const c)
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  filter_upwards [((eventually_inMean.1 (Metric.tendsto_nhds.1 h _ (half_pos e))).mul_const C).eventually_lt_const (u := ε / 2) (by simpa)] with i p
  have s := (w i).abs_sub_le (f := fun z => f ⟨i, z⟩) (g := fun _ => c)
  have t := (w i).le_add_prob (f := fun z => |f ⟨i, z⟩ - c|) (g := fun _ => ε / 2) (c := C) {z | ¬dist (f ⟨i, z⟩) c < ε / 2}
    (fun z n => (not_not.1 n).le) fun z _ => by linarith [u ⟨i, z⟩]
  simp only [Weight.const, Weight.IsMean.mass_eq, one_mul] at s t
  rw [Real.dist_eq]; linarith

theorem bdd_rk (x : ∀ i, (L i).Sub ι) : Bdd fun i => rk (x i) := .of_mem fun _ => ⟨rk_nonneg _, rk_le_card _⟩
theorem bdd_excess_family (x y : ∀ i, (L i).Sub ι) : Bdd fun i => exc (x i) (y i) := (bdd_rk _).sub (bdd_rk _)

theorem Prelimit.tendsto_mean_excess [∀ i, (w i).IsMean] (V : Prelimit (inMean l w) (fun x => L x.1) k) {X Y : k.Sub ι} {x y} (h : V.Rep X x) (h' : V.Rep Y y) :
    Tendsto (fun i => w i fun z => GaussianFoundations.exc (x ⟨i, z⟩) (y ⟨i, z⟩)) l (𝓝 (GaussianFoundations.exc X Y)) := tendsto_mean (V.exc h h') (bdd_excess_family x y)

end RankTwoForms.Descent
