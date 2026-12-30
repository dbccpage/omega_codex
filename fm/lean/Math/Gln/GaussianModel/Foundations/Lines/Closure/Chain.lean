import Gln.GaussianModel.Foundations.Galois.Roots.Limit

noncomputable section
namespace GaussianFoundations.NewPoints
open Galois Filter Topology
variable {Ω : Lin} [Tensor Ω] {T : Type}

variable (Ω) in
structure Ext where
  N : Lin
  [tensor : Tensor N]
  [complete : Complete N]
  j : SitedFieldEmbedding Ω N

attribute [instance] Ext.tensor Ext.complete

structure Ext.Hom (E E' : Ext Ω) where
  j : SitedFieldEmbedding E.N E'.N
  comm {ι : Type} [Finite ι] (X : Ω.Sub ι) : j (E.j X) = E'.j X

abbrev Ext.Hom.comp {E E' E'' : Ext Ω} (τ : E'.Hom E'') (σ : E.Hom E') : E.Hom E'' := ⟨τ.j.comp σ.j, by simp [σ.comm, τ.comm]⟩

theorem exists_ultra (𝒰 : Ultrafilter T) (K : T → Ext Ω) :
    ∃ (E : Ext Ω) (lim : ∀ {L : Ext Ω} {p : T → Prop}, (∀ᶠ k in 𝒰, p k) → (∀ k, p k → L.Hom (K k)) → L.Hom E),
      ∀ {L L' : Ext Ω} {p p' : T → Prop} (h : ∀ᶠ k in 𝒰, p k) (h' : ∀ᶠ k in 𝒰, p' k) (σ : ∀ k, p k → L.Hom (K k)) (σ' : ∀ k, p' k → L'.Hom (K k))
        {ι : Type} [Finite ι] (X : L.N.Sub ι) (X'), (∀ k m m', (σ k m).j X = (σ' k m').j X') → (lim h σ).j X = (lim h' σ').j X' := by
  classical
  let P := Families.supported fun k => (K k).N
  obtain ⟨M, _, Λ, _⟩ := UltraOn.exists_tensor 𝒰 P
  obtain ⟨N, _, _, ⟨j⟩⟩ := exists_complete M
  let t {L : Ext Ω} {p : T → Prop} (σ : ∀ k, p k → L.Hom (K k)) {ι : Type} [Finite ι] (X : L.N.Sub ι) (k) := if m : p k then (σ k m).j X else ⊥
  have mem {L : Ext Ω} {p : T → Prop} (σ : ∀ k, p k → L.Hom (K k)) {ι : Type} [Finite ι] (X : L.N.Sub ι) : P (t σ X) :=
    (exists_on X).imp fun S o => ⟨o.1, fun k => by unfold t; split; exacts [SitedFieldEmbedding.on _ o.2, Class.bot _]⟩
  have base {ι : Type} [Finite ι] (X : Ω.Sub ι) : P fun k => (K k).j X := (exists_on X).imp fun S o => ⟨o.1, fun k => SitedFieldEmbedding.on _ o.2⟩
  let E : Ext Ω := ⟨N, j.comp ⟨Λ.limEmb (fun k => (K k).j.toEmb) base, fun g X => by simpa using Λ.lim_perm g (base X)⟩⟩
  have (L : Ext Ω) (p : T → Prop) (h : ∀ᶠ k in 𝒰, p k) (σ : ∀ k, p k → L.Hom (K k)) :
      ∃ τ : L.Hom E, ∀ {ι : Type} [Finite ι] (X : L.N.Sub ι), τ.j X = j (Λ.lim (t σ X)) := by
    have key {ι : Type} [Finite ι] {X : L.N.Sub ι} {Y} (y : P Y) (e : ∀ k m, (σ k m).j X = Y k) : Λ.lim (t σ X) = Λ.lim Y :=
      Λ.lim_congr (mem σ X) y (h.mono fun k m => by simp [t, m, e])
    let φ : Hom L.N M := .mk' (fun X => Λ.lim (t σ X))
      (fun X Y => (key (P.inf (mem σ X) (mem σ Y)) fun k m => by simp [t, m]).trans (Λ.lim_inf (mem σ X) (mem σ Y)))
      (fun f X => (key (P.map (mem σ X)) fun k m => by simp [t, m]).trans (Λ.lim_map f (mem σ X)))
      (fun f X => (key (P.comap (mem σ X)) fun k m => by simp [t, m]).trans (Λ.lim_comap f (mem σ X)))
    exact ⟨⟨j.comp ⟨⟨φ, fun X => tendsto_nhds_unique (Λ.tendsto_rk (mem σ X)) (tendsto_nhds_of_eventually_eq (h.mono fun k m => by simp [t, m]))⟩,
      fun g X => (key (P.perm_mem g (mem σ X)) fun k m => by simp [t, m]).trans (Λ.lim_perm g (mem σ X))⟩,
      fun X => congrArg (j ·) (key (base X) fun k m => (σ k m).comm X)⟩, fun _ => rfl⟩
  choose lim e using this
  refine ⟨E, lim _ _, fun h h' σ σ' _ _ X X' q => ?_⟩
  rw [e, e, Λ.lim_congr (mem σ X) (mem σ' X') ((h.and h').mono fun k m => by simp [t, m, q k m.1 m.2])]

theorem exists_bound [LinearOrder T] (K : T → Ext Ω) : ∃ (E : Ext Ω) (lim : ∀ i, (∀ k, i < k → (K i).Hom (K k)) → (K i).Hom E),
    ∀ {i i'} (h : i < i') (σ : ∀ k, i < k → (K i).Hom (K k)) (σ' : ∀ k, i' < k → (K i').Hom (K k)) {ι : Type} [Finite ι] (X : (K i).N.Sub ι),
      (∀ k m, (σ' k m).j ((σ i' h).j X) = (σ k (h.trans m)).j X) → (lim i' σ').j ((σ i' h).j X) = (lim i σ).j X := by
  obtain _ | _ := isEmpty_or_nonempty T
  · obtain ⟨N, _, _, ⟨j⟩⟩ := exists_complete Ω; exact ⟨⟨N, j⟩, isEmptyElim, fun {i} => isEmptyElim i⟩
  obtain ⟨E, lim, e⟩ := exists_ultra (.of atTop) K
  refine ⟨E, fun i σ => lim (Ultrafilter.of_le _ (eventually_ge_atTop i)) fun k (m : i ≤ k) =>
    if q : i = k then q ▸ ⟨.id _, fun _ => rfl⟩ else σ k (m.lt_of_ne q), fun {i i'} h σ σ' _ _ X q => e _ _ _ _ _ _ fun k m _ => ?_⟩
  obtain rfl | m := eq_or_lt_of_le m
  · simp [h.ne]
  · simp [m.ne, (h.trans m).ne, q]

theorem exists_chain [LinearOrder T] [WellFoundedLT T] (P : T → ∀ E E' : Ext Ω, E.Hom E' → Prop) (h : ∀ t E, ∃ E' σ, P t E E' σ) :
    ∃ (E K : T → Ext Ω) (σ : ∀ t, (E t).Hom (K t)) (Z : Ext Ω) (e : ∀ t, (K t).Hom Z), (∀ t, P t _ _ (σ t)) ∧
      ∀ {s t}, s < t → (e s).j.range ≤ ((e t).comp (σ t)).j.range := by
  choose next h using h
  obtain ⟨K, k⟩ : ∃ K : T → Ext Ω, ∀ t, K t = next t (exists_bound fun s : Set.Iio t => K s).choose :=
    ⟨WellFoundedLT.fix fun t K => next t (exists_bound fun s : Set.Iio t => K s s.2).choose, WellFoundedLT.fix_eq _⟩
  have (t : T) : ∃ σ, P t (exists_bound fun s : Set.Iio t => K s).choose (K t) σ := k t ▸ h t _
  choose σ p using this
  choose lim q using fun t : T => (exists_bound fun s : Set.Iio t => K s).choose_spec
  obtain ⟨e, he⟩ : ∃ e : ∀ t s, s < t → (K s).Hom (K t), ∀ t, e t = fun s l => (σ t).comp (lim t ⟨s, l⟩ fun k m => e k s m) :=
    ⟨WellFoundedLT.fix fun t e s l => (σ t).comp (lim t ⟨s, l⟩ fun k m => e k k.2 s m), WellFoundedLT.fix_eq _⟩
  have coh {r s} (l : r < s) {ι : Type} [Finite ι] (X : (K r).N.Sub ι) (t) (m : s < t) : (e t s m).j ((e s r l).j X) = (e t r (l.trans m)).j X := by
    induction t using WellFoundedLT.induction with | _ t ih
    rw [he t]
    exact congrArg ((σ t).j ·) (q t (i := ⟨r, l.trans m⟩) (i' := ⟨s, m⟩) l (fun k m => e k r m) (fun k m => e k s m) X fun k m => ih k k.2 m)
  obtain ⟨Z, top, q⟩ := exists_bound K
  refine ⟨_, K, σ, Z, fun s => top s fun k m => e k s m, p, fun {s t} l => (SitedFieldEmbedding.range_le _).2 fun ι _ X => ?_⟩
  rw [← q l (fun k m => e k s m) (fun k m => e k t m) X (coh l X), he t]
  exact ((top t fun k m => e k t m).comp (σ t)).j.range_self _

theorem exists_forall (E : Ext Ω) (P : T → ∀ E' : Ext Ω, E.Hom E' → Prop) (up : ∀ {t E' E'' σ} (τ : Ext.Hom E' E''), P t E' σ → P t E'' (τ.comp σ)) :
    ∃ (E' : Ext Ω) (σ : E.Hom E'), ∀ {t E''} (τ : E'.Hom E''), P t E'' (τ.comp σ) → P t E' σ := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT T
  let Q (t) (F : Ext E.N) := P t ⟨F.N, F.j.comp E.j⟩ ⟨F.j, fun _ => rfl⟩
  have up' {t E' E'' σ σ'} (p : P t E' σ) (j : SitedFieldEmbedding E'.N E''.N) (e : ∀ {ι : Type} [Finite ι] (X : E.N.Sub ι), j (σ.j X) = (σ' : E.Hom E'').j X) :
      P t E'' σ' := by
    convert up ⟨j, fun X => by rw [← σ.comm, e, σ'.comm]⟩ p
    cases σ'; congr; ext1; exact (e _).symm
  obtain ⟨F, K, σ, Z, e, p, -⟩ := exists_chain (fun t (F F' : Ext E.N) _ => ∀ F'', F.Hom F'' → Q t F'' → Q t F') fun t F => by
    by_cases h : ∃ (F' : _) (_ : F.Hom F'), Q t F'
    · obtain ⟨F', σ, q⟩ := h; exact ⟨F', σ, fun _ _ _ => q⟩
    · exact ⟨F, ⟨.id _, fun _ => rfl⟩, fun F' σ q => (h ⟨F', σ, q⟩).elim⟩
  exact ⟨⟨Z.N, Z.j.comp E.j⟩, ⟨Z.j, fun _ => rfl⟩, fun {t E''} τ q => up'
    (p t ⟨E''.N, τ.j.comp Z.j⟩ (.comp (E' := Z) ⟨τ.j, fun _ => rfl⟩ ((e t).comp (σ t))) (up' q (.id _) fun _ => rfl)) (e t).j (e t).comm⟩

theorem exists_long : ∃ (T : Type) (_ : LinearOrder T) (_ : WellFoundedLT T) (_ : Nonempty T), ∀ f : ℕ → T, ∃ t, ∀ n, f n < t := by
  let T := (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType
  have u : Uncountable T := Cardinal.aleph0_lt_mk_iff.1 (by simp [T])
  refine ⟨T, inferInstance, inferInstance, inferInstance, fun f => ?_⟩
  have c (t : T) : (Set.Iic t).Countable := Set.Iio_insert (a := t) ▸ .insert _
    (Cardinal.le_aleph0_iff_set_countable.1 (Cardinal.lt_aleph_one_iff.1 (by simpa [T] using Cardinal.mk_Iio_lt t (by simp [T]))))
  by_contra! h
  exact Set.not_countable_univ ((Set.countable_iUnion fun n => c (f n)).mono fun t _ => Set.mem_iUnion.2 (h t))

theorem exists_closed {ι : T → ℕ → Type} [∀ p n, Finite (ι p n)] (Φ : ∀ p (E : Ext Ω), (∀ n, E.N.Sub (ι p n)) → Prop)
    (up : ∀ {p E E' X} (σ : Ext.Hom E E'), Φ p E X → Φ p E' fun n => σ.j (X n)) :
    ∃ E : Ext Ω, ∀ p X {E'} (σ : E.Hom E'), (Φ p E' fun n => σ.j (X n)) → Φ p E X := by
  obtain ⟨W, _, _, _, long⟩ := exists_long
  obtain ⟨E, K, σ, Z, e, solve, le⟩ := exists_chain (T := W) (fun _ E K σ => ∀ p (X : ∀ n, E.N.Sub (ι p n)) {E'} (τ : K.Hom E'),
      (Φ p E' fun n => τ.j (σ.j (X n))) → Φ p K fun n => σ.j (X n)) fun _ E =>
    let ⟨K, σ, h⟩ := exists_forall E (fun (t : Σ p, ∀ n, E.N.Sub (ι p n)) K σ => Φ t.1 K fun n => σ.j (t.2 n)) fun τ h => up τ h
    ⟨K, σ, fun p X _ => h (t := ⟨p, X⟩)⟩
  let G (t) := ((e t).comp (σ t)).j.range
  have mono {s t} (l : s < t) : G s ≤ G t := (SitedFieldEmbedding.range_le _).2 fun _ _ X => le l ((e s).j.range_self ((σ s).j X))
  let F : SubField Z.N :=
    { Mem X := ∀ᶠ t in atTop, G t X
      top := .of_forall fun t => (G t).top
      inf h h' := (h.and h').mono fun t h => (G t).inf h.1 h.2
      map h := h.mono fun t => (G t).map
      comap h := h.mono fun t => (G t).comap
      perm_mem g _ h := h.mono fun t => (G t).perm_mem g
      closed ι _ := IsSeqClosed.isClosed fun X Y h lim => by
        choose f h using fun n => (h n).exists
        obtain ⟨s, l⟩ := long f
        exact (eventually_ge_atTop s).mono fun t m => ((G t).closed ι).isSeqClosed (fun n => mono ((l n).trans_le m) (h n)) lim }
  have mem (t) ⦃ι : Type⦄ [Finite ι] (X : (K t).N.Sub ι) : F.incl.range ((e t).j X) := by
    obtain ⟨s, l⟩ := long fun _ => t
    rw [F.range_incl]; exact (eventually_ge_atTop s).mono fun _ m => le ((l 0).trans_le m) ((e t).j.range_self X)
  obtain ⟨j, hj⟩ := F.incl.exists_lift Z.j fun _ _ X => (e (Classical.arbitrary _)).comm X ▸ mem _ _
  refine ⟨⟨F.lin, j⟩, fun p X E' τ h => ?_⟩
  choose f m using fun n => Eventually.exists (F.incl_mem (X n))
  obtain ⟨t, l⟩ := long f
  choose Y y using fun n => (SitedFieldEmbedding.range_apply _).1 (mono (l n) (m n))
  obtain ⟨i, hi⟩ := F.incl.exists_lift (e t).j (mem t)
  obtain rfl : X = fun n => i ((σ t).j (Y n)) := funext fun n => F.incl.eq_iff.1 ((y n).symm.trans (hi _).symm)
  let k : (K t).Hom ⟨F.lin, j⟩ := ⟨i, fun X => F.incl.eq_iff.1 (by rw [hi, hj, (e t).comm])⟩
  exact up k (solve t p Y (τ.comp k) h)

end GaussianFoundations.NewPoints
