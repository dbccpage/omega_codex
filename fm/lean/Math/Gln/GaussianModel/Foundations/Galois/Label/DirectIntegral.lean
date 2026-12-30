import Gln.GaussianModel.Foundations.Galois.Label.FiniteIntegral
import Gln.GaussianModel.Foundations.Sites.Words
import Gln.GaussianModel.Foundations.Classes.LinearRelations

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub MeasureTheory Filter Topology Set
variable {L L' : Lin} [Tensor L] [Tensor L'] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {T U β : Type*} [MeasurableSpace T] [MeasurableSpace U]
  {S : Set Site} {V : Set T} {A B : T → L.Sub ι} {X Y : L.Sub ι}

theorem dist_le_card (X Y : L.Sub ι) : dist X Y ≤ Nat.card ι := by linarith [dist_eq_rk X Y, rk_le_card (X ⊔ Y), rk_nonneg (X ⊓ Y)]

theorem integrable_dist {μ : Measure T} [IsFiniteMeasure μ] (a : StronglyMeasurable A) (b : StronglyMeasurable B) :
    Integrable (fun t => dist (A t) (B t)) μ := .of_bound (a.dist b).aestronglyMeasurable (Nat.card ι) (by simp [dist_le_card])

theorem integrable_rk {μ : Measure T} [IsFiniteMeasure μ] (a : StronglyMeasurable A) : Integrable (fun t => rk (A t)) μ := by
  simpa using integrable_dist (μ := μ) a (stronglyMeasurable_const (b := ⊥))

theorem tendsto_integral_dist (μ : Measure T) [IsFiniteMeasure μ] {C D : ℕ → T → L.Sub ι} (c : ∀ n, StronglyMeasurable (C n))
    (d : ∀ n, StronglyMeasurable (D n)) (a : ∀ t, Tendsto (C · t) atTop (𝓝 (A t))) (b : ∀ t, Tendsto (D · t) atTop (𝓝 (B t))) :
    Tendsto (fun n => ∫ t, dist (C n t) (D n t) ∂μ) atTop (𝓝 (∫ t, dist (A t) (B t) ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => Nat.card ι) (fun n => ((c n).dist (d n)).aestronglyMeasurable) (integrable_const _)
    (by simp [dist_le_card]) (.of_forall fun t => (a t).dist (b t))

namespace Label
variable {u : Label L T}

structure Integrand (u : Label L T) (A : T → L.Sub ι) : Prop where
  measurable : StronglyMeasurable A
  apart (t V) : Indep (A t) (u V)

structure HasIntegral (u : Label L T) (A : T → L.Sub ι) (X : L.Sub ι) : Prop extends u.Integrand A where
  eq : u.integral A = X

theorem hasIntegral (m : StronglyMeasurable A) (o : u.In (On S)) (a : ∀ t, On Sᶜ (A t)) : u.HasIntegral A (u.integral A) :=
  ⟨⟨m, fun t V => (On.indep_compl (o V) (a t)).symm⟩, rfl⟩

theorem hasIntegral_of_continuous [TopologicalSpace T] [OpensMeasurableSpace T] [CompactSpace T] (c : Continuous A) (o : u.In (On S))
    (a : ∀ t, On Sᶜ (A t)) : u.HasIntegral A (u.integral A) := by
  borelize (L.Sub ι)
  exact hasIntegral (stronglyMeasurable_iff_measurable_separable.2 ⟨c.measurable, (isCompact_range c).isSeparable⟩) o a

theorem Integrand.of_range (h : u.Integrand A) (l : range B ⊆ range A) (t V) : Indep (B t) (u V) :=
  let ⟨s, e⟩ := l ⟨t, rfl⟩; e ▸ h.apart s V

theorem Integrand.exists_approx (h : u.Integrand A) :
    ∃ B : ℕ → SimpleFunc T (L.Sub ι), (∀ n, range (B n) ⊆ range A) ∧ ∀ t, Tendsto (B · t) atTop (𝓝 (A t)) := by
  borelize (L.Sub ι)
  obtain ⟨t⟩ := u.nonempty
  have := h.measurable.isSeparable_range.separableSpace
  exact ⟨SimpleFunc.approxOn A h.measurable.measurable (range A) _ ⟨t, rfl⟩, fun n => range_subset_iff.2 (SimpleFunc.approxOn_mem _ _ n),
    fun t => SimpleFunc.tendsto_approxOn _ _ (subset_closure ⟨t, rfl⟩)⟩

theorem HasIntegral.congr (h : u.HasIntegral A X) (e : ∀ t, A t = B t) : u.HasIntegral B X := funext e ▸ h
theorem HasIntegral.unique (h : u.HasIntegral A X) (k : u.HasIntegral B Y) (e : ∀ t, A t = B t) : X = Y := (h.congr e).eq.symm.trans k.eq

variable [Complete L]

theorem Integrand.dist_sum (h : u.Integrand A) {C : SimpleFunc T (L.Sub ι)} (c : ∀ t V, Indep (C t) (u V)) :
    dist (u.integral A) (u.sum C) = ∫ t, dist (A t) (C t) ∂u.law := by
  obtain ⟨B, r, l⟩ := h.exists_approx
  have z : Tendsto (fun n => ∫ t, dist (A t) (B n t) ∂u.law) atTop (𝓝 0) := by
    simpa using tendsto_integral_dist u.law (fun _ => h.measurable) (fun n => (B n).stronglyMeasurable) (fun _ => tendsto_const_nhds) l
  have k (C : SimpleFunc T (L.Sub ι)) (c : ∀ t V, Indep (C t) (u V)) :=
    (tendsto_integral_dist u.law (fun n => (B n).stronglyMeasurable) (fun _ => C.stronglyMeasurable) l fun _ => tendsto_const_nhds).congr
      fun n => (u.dist_sum (h.of_range (r n)) c).symm
  obtain ⟨X, e⟩ := exists_dist_eq (fun C : {C : SimpleFunc T (L.Sub ι) // range C ⊆ range A} => u.sum C.1)
    (fun C => ∫ t, dist (A t) (C.1 t) ∂u.law) (fun n => ⟨B n, r n⟩) z fun C => k _ (h.of_range C.2)
  have e n : dist (u.integral A) (u.sum (B n)) = _ := Classical.epsilon_spec (p := fun X => ∀ B : SimpleFunc T (L.Sub ι),
    range B ⊆ range A → dist X (u.sum B) = ∫ t, dist (A t) (B t) ∂u.law) ⟨X, Subtype.forall.1 e⟩ (B n) (r n)
  exact tendsto_nhds_unique ((tendsto_iff_dist_tendsto_zero.2 (z.congr fun n => by rw [dist_comm, e])).dist tendsto_const_nhds) (k C c)

theorem hasIntegral_sum {C : SimpleFunc T (L.Sub ι)} (c : ∀ t V, Indep (C t) (u V)) : u.HasIntegral C (u.sum C) :=
  have h : u.Integrand C := ⟨C.stronglyMeasurable, c⟩
  ⟨h, by simpa using h.dist_sum c⟩

theorem hasIntegral_const (i : ∀ V, Indep X (u V)) : u.HasIntegral (fun _ => X) X := by
  simpa using! hasIntegral_sum (C := .const T X) fun _ => i

theorem hasIntegral_on (o : u.In (On S)) (x : On Sᶜ X) : u.HasIntegral (fun _ => X) X := hasIntegral_const fun V => (On.indep_compl (o V) x).symm

theorem hasIntegral_event (u : Label L T) [DecidablePred (· ∈ V)] (h : MeasurableSet V) :
    u.HasIntegral (fun t => if t ∈ V then ⊤ else ⊥) ((u V).pow ι) := by
  have := hasIntegral_sum (u := u) (ι := ι) (C := .piecewise V h (.const T ⊤) (.const T ⊥)) fun t _ => by by_cases k : t ∈ V <;> simp [k]
  rw [sum_piecewise, top_inf_eq] at this
  exact this.congr fun t => by split_ifs with k <;> simp [k]

theorem hasIntegral_finite [Fintype T] [MeasurableSingletonClass T] (i : ∀ t V, Indep (A t) (u V)) :
    u.HasIntegral A (Finset.univ.sup fun t => A t ⊓ (u {t}).pow ι) := by
  have := hasIntegral_sum (C := (SimpleFunc.ofFinite id).map A) i
  rwa [sum_map _ _ _ fun t => inv_of_indep (i _), show (SimpleFunc.ofFinite (id : T → T)).range = .univ from
    Finset.eq_univ_of_forall fun t => SimpleFunc.mem_range.2 ⟨t, rfl⟩] at this

omit [Complete L] in
theorem in_of_finite [Finite T] [MeasurableSingletonClass T] {P : Class L} (h : ∀ t, P (u {t})) : u.In P := fun V => by
  induction V, V.toFinite using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ p => rw [insert_eq, u.union .of_discrete .of_discrete]; exact P.sup (h _) p

namespace HasIntegral

theorem tendsto_sum (h : u.HasIntegral A X) {C : ℕ → SimpleFunc T (L.Sub ι)} (c : ∀ n t V, Indep (C n t) (u V))
    (l : ∀ t, Tendsto (C · t) atTop (𝓝 (A t))) : Tendsto (fun n => u.sum (C n)) atTop (𝓝 X) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm _ X, ← h.dist_sum (c _), h.eq] using
    tendsto_integral_dist u.law (fun _ => h.measurable) (fun n => (C n).stronglyMeasurable) (fun _ => tendsto_const_nhds) l

theorem exists_seq (h : u.HasIntegral A X) : ∃ C : ℕ → SimpleFunc T (L.Sub ι), (∀ n t V, Indep (C n t) (u V)) ∧
    (∀ t, Tendsto (C · t) atTop (𝓝 (A t))) ∧ Tendsto (fun n => u.sum (C n)) atTop (𝓝 X) ∧ ∀ n t, ∃ s, A s = C n t :=
  let ⟨C, r, l⟩ := h.exists_approx
  ⟨C, fun n => h.of_range (r n), l, h.tendsto_sum (fun n => h.of_range (r n)) l, fun n t => r n ⟨t, rfl⟩⟩

theorem dist_eq (h : u.HasIntegral A X) (k : u.HasIntegral B Y) : dist X Y = ∫ t, dist (A t) (B t) ∂u.law := by
  obtain ⟨C, c, a, x, -⟩ := h.exists_seq; obtain ⟨D, d, b, y, -⟩ := k.exists_seq
  exact tendsto_nhds_unique ((x.dist y).congr fun n => u.dist_sum (c n) (d n))
    (tendsto_integral_dist _ (fun n => (C n).stronglyMeasurable) (fun n => (D n).stronglyMeasurable) a b)

protected theorem bot : u.HasIntegral (fun _ => ⊥) (⊥ : L.Sub ι) := hasIntegral_const (by simp)
protected theorem top : u.HasIntegral (fun _ => ⊤) (⊤ : L.Sub ι) := hasIntegral_const (by simp)

theorem rk_eq (h : u.HasIntegral A X) : rk X = ∫ t, rk (A t) ∂u.law := by simpa using h.dist_eq .bot

theorem mem {P : Class L} (h : u.HasIntegral A X) (c : P.Closed) (p : u.In P) (a : ∀ t, P (A t)) : P X :=
  let ⟨_, _, _, x, r⟩ := h.exists_seq
  c.of_tendsto x (.of_forall fun n => p.sum fun t => let ⟨s, e⟩ := r n t; e ▸ a s)

protected theorem tendsto {C : ℕ → T → L.Sub ι} {Y : ℕ → L.Sub ι} (h : u.HasIntegral A X) (k : ∀ n, u.HasIntegral (C n) (Y n))
    (l : ∀ t, Tendsto (C · t) atTop (𝓝 (A t))) : Tendsto Y atTop (𝓝 X) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [(k _).dist_eq h] using tendsto_integral_dist u.law (fun n => (k n).measurable) (fun _ => h.measurable) l fun _ => tendsto_const_nhds

protected theorem sup (h : u.HasIntegral A X) (k : u.HasIntegral B Y) : u.HasIntegral (fun t => A t ⊔ B t) (X ⊔ Y) := by
  obtain ⟨C, c, a, x, -⟩ := h.exists_seq; obtain ⟨D, d, b, y, -⟩ := k.exists_seq
  have i : u.Integrand fun t => A t ⊔ B t := ⟨h.measurable.sup k.measurable, fun t V => (h.apart t V).sup_left (k.apart t V)⟩
  refine ⟨i, tendsto_nhds_unique (tendsto_sum ⟨i, rfl⟩ (C := fun n => C n ⊔ D n) (fun n t V => (c n t V).sup_left (d n t V))
    fun t => (a t).sup_nhds (b t)) ((x.sup_nhds y).congr fun n => ?_)⟩
  exact (u.sum_sup (fun t => inv_of_indep (c n t)) fun t => inv_of_indep (d n t)).symm

protected theorem inf (h : u.HasIntegral A X) (k : u.HasIntegral B Y) : u.HasIntegral (fun t => A t ⊓ B t) (X ⊓ Y) := by
  obtain ⟨C, c, a, x, -⟩ := h.exists_seq; obtain ⟨D, d, b, y, -⟩ := k.exists_seq
  have i : u.Integrand fun t => A t ⊓ B t := ⟨h.measurable.inf k.measurable, fun t V => (h.apart t V).inf_left (k.apart t V)⟩
  refine ⟨i, tendsto_nhds_unique (tendsto_sum ⟨i, rfl⟩ (C := fun n => C n ⊓ D n) (fun n t V => (c n t V).inf_left (d n t V))
    fun t => (a t).inf_nhds (b t)) ((x.inf_nhds y).congr fun n => ?_)⟩
  exact (u.sum_inf (fun t => inv_of_indep (c n t)) fun t => inv_of_indep (d n t)).symm

protected theorem map (h : u.HasIntegral A X) (f : Mat ι κ) : u.HasIntegral (fun t => (A t).map f) (X.map f) := by
  obtain ⟨C, c, a, x, -⟩ := h.exists_seq
  have i : u.Integrand fun t => (A t).map f := ⟨(continuous_map f).comp_stronglyMeasurable h.measurable, fun t V => (Apart _).map (h.apart t V)⟩
  exact ⟨i, tendsto_nhds_unique (tendsto_sum ⟨i, rfl⟩ (C := fun n => (C n).map (Lin.Sub.map f)) (fun n t V => (Apart _).map (c n t V))
    fun t => tendsto_mapSub f (a t)) ((tendsto_mapSub f x).congr fun n => (u.sum_mat (c n) f).symm)⟩

theorem le (h : u.HasIntegral A X) (k : u.HasIntegral B Y) (l : ∀ t, A t ≤ B t) : X ≤ Y := sup_eq_right.1 ((h.sup k).unique k (by simpa))

theorem exc_eq_integral (h : u.HasIntegral A X) (k : u.HasIntegral B Y) : exc X Y = ∫ t, exc (A t) (B t) ∂u.law := by
  rw [exc, (h.sup k).rk_eq, k.rk_eq]; exact (integral_sub (integrable_rk (h.sup k).measurable) (integrable_rk k.measurable)).symm

protected theorem comap (h : u.HasIntegral A X) (f : Mat κ ι) : u.HasIntegral (fun t => (A t).comap f) (X.comap f) := by
  have i : u.HasIntegral (fun t => (A t).comap f) _ :=
    ⟨⟨(continuous_comap f).comp_stronglyMeasurable h.measurable, fun t V => (Apart _).comap (h.apart t V)⟩, rfl⟩
  refine ⟨i.1, eq_of_le_of_rk_le (Lin.Sub.map_le_iff.1 ((i.map f).le h fun _ => Lin.Sub.map_le_iff.2 le_rfl)) ?_⟩
  have k := HasIntegral.top (u := u) |>.map f
  simp_rw [i.rk_eq, rk_comap, k.exc_eq_integral h]
  rw [integral_sub (integrable_const _) (by exact (integrable_rk (k.sup h).measurable).sub (integrable_rk h.measurable))]; simp

variable {C : T → L.Sub κ} {Z : L.Sub κ}

protected theorem prod (h : u.HasIntegral A X) (k : u.HasIntegral C Z) : u.HasIntegral (fun t => (A t).prod (C t)) (X.prod Z) :=
  (h.comap _).inf (k.comap _)

protected theorem finsetInf {s : Finset β} {A : T → β → L.Sub ι} {X : β → L.Sub ι} (h : ∀ a ∈ s, u.HasIntegral (A · a) (X a)) :
    u.HasIntegral (fun t => s.inf (A t)) (s.inf X) := by
  induction s using Finset.cons_induction with
  | empty => exact .top
  | cons a s _ k => simpa only [Finset.inf_cons] using (h a (by simp)).inf (k fun a m => h a (by simp [m]))

protected theorem inter {A : T → α → L.Sub ι} {X : α → L.Sub ι} (h : ∀ a, u.HasIntegral (A · a) (X a)) :
    u.HasIntegral (fun t => inter (A t)) (inter X) := .finsetInf fun a _ => h a
protected theorem pi {A : T → α → L.Sub ι} {X : α → L.Sub ι} (h : ∀ a, u.HasIntegral (A · a) (X a)) :
    u.HasIntegral (fun t => .pi (A t)) (.pi X) := .inter fun a => (h a).comap _
protected theorem sigma {ι : α → Type} [∀ a, Finite (ι a)] {A : T → ∀ a, L.Sub (ι a)} {X : ∀ a, L.Sub (ι a)}
    (h : ∀ a, u.HasIntegral (A · a) (X a)) : u.HasIntegral (fun t => .sigma (A t)) (.sigma X) := .inter fun a => (h a).comap _
protected theorem left (h : u.HasIntegral A X) : u.HasIntegral (fun t => (A t).left κ) (X.left κ) := .inter fun _ => h.comap _
protected theorem right (h : u.HasIntegral A X) : u.HasIntegral (fun t => (A t).right κ) (X.right κ) := .inter fun _ => h.comap _
protected theorem pow {A : T → L.Sub Unit} {X} (h : u.HasIntegral A X) : u.HasIntegral (fun t => (A t).pow κ) (X.pow κ) := .inter fun _ => h.comap _
protected theorem tens (h : u.HasIntegral A X) (k : u.HasIntegral C Z) : u.HasIntegral (fun t => (A t).tens (C t)) (X.tens Z) := h.left.inf k.right
protected theorem relImage {R : T → L.Sub (ι ⊕ κ)} {Z} (k : u.HasIntegral R Z) (h : u.HasIntegral A X) :
    u.HasIntegral (fun t => (R t).relImage (A t)) (Z.relImage X) := ((h.comap _).inf k).map _

protected theorem sorted {A : T → ℕ → L.Sub ι} {X : ℕ → L.Sub ι} (h : ∀ a, u.HasIntegral (A · a) (X a)) :
    ∀ j r, u.HasIntegral (fun t => sorted (A t) j r) (sorted X j r)
  | _, 0 => by simpa using .top
  | 0, _ + 1 => .bot
  | j + 1, r + 1 => (HasIntegral.sorted h j _).sup ((HasIntegral.sorted h j r).inf (h j))

theorem dist_inf_event (h : u.HasIntegral A X) (k : u.HasIntegral B Y) (m : MeasurableSet V) :
    dist (X ⊓ (u V).pow ι) (Y ⊓ (u V).pow ι) = ∫ t in V, dist (A t) (B t) ∂u.law := by
  classical
  rw [(h.inf (u.hasIntegral_event m)).dist_eq (k.inf (u.hasIntegral_event m)), ← integral_indicator m]
  congr! with t; split_ifs with e <;> simp [e]

theorem inv (h : u.HasIntegral A X) : u.Inv X := h.mem u.closed_inv u.in_inv fun t => inv_of_indep (h.apart t)

theorem of_emb [Complete L'] (h : u.HasIntegral A X) (φ : Emb L L') (j : ∀ t V, Indep (φ (A t)) (φ (u V))) :
    (u.image φ).HasIntegral (fun t => φ (A t)) (φ X) := by
  obtain ⟨C, c, a, x, r⟩ := h.exists_seq
  have i : (u.image φ).Integrand fun t => φ (A t) := ⟨φ.continuous.comp_stronglyMeasurable h.measurable, j⟩
  exact ⟨i, tendsto_nhds_unique (tendsto_sum ⟨i, rfl⟩ (C := fun n => (C n).map (φ ·))
    (fun n t V => by obtain ⟨s, e⟩ := r n t; simpa [e] using j s V) fun t => (φ.continuous.tendsto _).comp (a t))
    (((φ.continuous.tendsto _).comp x).congr fun n => u.map_sum φ fun t => inv_of_indep (c n t))⟩

protected theorem image [Complete L'] (h : u.HasIntegral A X) (σ : SitedFieldEmbedding L L') : (u.image σ.toEmb).HasIntegral (fun t => σ (A t)) (σ X) :=
  h.of_emb _ fun t V => (h.apart t V).imp fun _ => .imp σ.on σ.on

theorem copy (h : u.HasIntegral A X) (g) : (u.image (perm g)).HasIntegral (fun t => perm g (A t)) (perm g X) :=
  h.of_emb _ fun t V => (h.apart t V).perm g

theorem of_map {f : T → U} {m} {A : U → L.Sub ι} (h : (u.map f m).HasIntegral A X) (j : ∀ t V, Indep (A t) (u V)) :
    u.HasIntegral (fun t => A (f t)) X := by
  obtain ⟨C, -, a, x, r⟩ := h.exists_seq
  have c n t V : Indep (C n t) (u V) := let ⟨s, e⟩ := r n t; e ▸ j s V
  have i : u.Integrand fun t => A (f t) := ⟨h.measurable.comp_measurable m, fun _ => j _⟩
  refine ⟨i, tendsto_nhds_unique (tendsto_sum ⟨i, rfl⟩ (C := fun n => (C n).comp f m) (fun n _ => c n _) fun _ => a _) (x.congr fun n => ?_)⟩
  refine le_antisymm ((sum_le_iff _).2 fun s => ?_) (u.sum_le_iff.2 fun t => ?_)
  · rw [map_apply _ ((C n).measurableSet_fiber _)]
    obtain e | ⟨t, e⟩ := (f ⁻¹' C n ⁻¹' {C n s}).eq_empty_or_nonempty; · simp [e]
    rw [← show C n (f t) = C n s from e]; exact u.le_sum (A := (C n).comp f m) t fun _ => id
  · simpa [(C n).measurableSet_fiber] using! (u.map f m).le_sum (A := C n) (f t) (V := C n ⁻¹' {C n (f t)}) fun _ => id

end HasIntegral

theorem hasIntegral_map {f : T → U} (m : Measurable f) {A : U → L.Sub ι} (a : StronglyMeasurable A) (j : ∀ t V, Indep (A t) (u V)) :
    (u.map f m).HasIntegral A X ↔ u.HasIntegral (fun t => A (f t)) X :=
  have i : (u.map f m).Integrand A := ⟨a, fun t V => .symm (In.map (P := Apart (A t)) (fun V => (j t V).symm) V)⟩
  ⟨(·.of_map j), fun h => ⟨i, (HasIntegral.of_map ⟨i, rfl⟩ j).unique h fun _ => rfl⟩⟩

end Label

namespace Action.Normal
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {ρ : Action G L} {u : Label L G} (n : ρ.Normal u)
include n

theorem copy (g) : ρ.Normal (u.image (perm g)) := fun k V h => by simp [n k V h]

variable [IsTopologicalGroup G] [BorelSpace G]

theorem image_eq (g : G) : u.image (ρ g).toEmb = u.map (· * g⁻¹) := Label.ext fun V h => by simp [n g V h, h]

theorem fixed_integral [Complete L] [CompactSpace G] (o : u.In (On S)) (x : On Sᶜ X) : ρ.fixed (u.integral fun g => ρ g X) := by
  have h {X : L.Sub ι} (x : On Sᶜ X) := Label.hasIntegral_of_continuous (ρ.continuous X) o fun g => (ρ g).on x
  refine ρ.fixed_apply.2 fun g => ?_
  have := (h x).image (ρ g)
  rw [n.image_eq] at this
  exact (this.of_map fun _ V => (On.indep_compl (o V) (by simpa)).symm).unique (h x) (by simp [mul_apply])

end Action.Normal
end GaussianFoundations.Galois
