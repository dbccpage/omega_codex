import Gln.GaussianModel.SteinbergForms.Descent.Classes.Cycles
import Gln.GaussianModel.SteinbergForms.Descent.Classes.CountableSplittings
import Gln.GaussianModel.SteinbergForms.Descent.Classes.RationalSplitting

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SteinbergForms.Cycle
open Nullstellensatz (toFin)

variable {Ω Ω' K : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : DimGroup} {P P' ι κ μ : Type} [MulAction G P] [MulAction G P']
  {S : Variety Ω G P} {S' : Variety Ω' G P'} {F : S.Ground} {F' : S'.Ground} [Tensor K] [Complete K] {j : PartialFieldEmb F.const K} [Fintype ι] [Finite κ] [Finite μ]
  {U : Set Site} {v ε δ : ℝ}

abbrev Cycle.Stop.sheaf (T : Stop Ω G P ι) (f : F.Hom F') (m : ∀ i, T.frame i ∈ F.frames) (X : Ω'.Sub Unit) : Sheaf Ω' G P' ι := ⟨T.toTuple.map f m, T.cell, X⟩

theorem Variety.Ground.Over.fits_iff (R : F.Over j) {T ψ} (m : T ∈ F.frames) : R.X.Fits (R.hom.frame T) ψ ↔ S.Fits T ψ :=
  ⟨fun f => ⟨F.subset m, R.like.nhd_eq ▸ f.small, by simpa [R.like.bound_eq, R.hom.width_eq m] using f.wide⟩,
    fun f => ⟨R.ground.subset (R.hom.mem m), R.like.nhd_eq ▸ f.small, by simpa [R.like.bound_eq, R.hom.width_eq m] using f.wide⟩⟩

instance [S.Smooth] (R : F.Over j) : R.X.Smooth := R.like.smooth

namespace Cyc

variable (K) in
structure Mark where
  {n : ℕ}
  sub : K.Sub (Fin n)
  {off : Set Site}
  countable : off.Countable
  on : On offᶜ sub

structure Copy (_ : PartialFieldEmb F.const K) where
  {N : Lin}
  [tensor : Tensor N]
  [complete : Complete N]
  {base : PartialFieldEmb F.const N}
  R : F.Over base
  {dom : Class K}
  σ : PartialRankEmbedding dom N

attribute [instance] Copy.tensor Copy.complete

def Copy.Keeps (c : Copy j) (p : Mark K) : Prop := c.dom p.sub ∧ On p.offᶜ (c.σ p.sub) ∧ ∀ A, F.const A → j A = p.sub → c.σ p.sub = c.base A

variable (j) in
abbrev faithful : Filter (Copy j) := .countableGenerate (Set.range fun p => {c | c.Keeps p})

omit [Complete K] in
theorem eventually_keeps {X : K.Sub κ} (u : U.Countable) (o : On Uᶜ X) :
    ∀ᶠ c in faithful j, c.dom X ∧ On Uᶜ (c.σ X) ∧ ∀ A, F.const A → j A = X → c.σ X = c.base A := by
  filter_upwards [show _ ∈ faithful j from CountableGenerateSets.basic ⟨⟨toFin X, u, (Nullstellensatz.mem_toFin _).2 o⟩, rfl⟩] with c h
  have d := (Nullstellensatz.mem_toFin _).1 h.1
  refine ⟨d, (Nullstellensatz.mem_toFin _).1 (by simpa only [toFin, c.σ.map_reindex _ d] using h.2.1), fun A a e => Nullstellensatz.toFin_inj.1 ?_⟩
  simpa [toFin, PHom.map_reindex _ _ d, PHom.map_reindex _ _ a, e] using h.2.2 (toFin A) ((Nullstellensatz.mem_toFin _).2 a)

omit [Complete K] in
theorem eventually_dom (X : K.Sub κ) : ∀ᶠ c in faithful j, c.dom X :=
  (eventually_keeps Set.countable_empty (On.mono (exists_on X).choose_spec.2 (by simp))).mono fun _ h => h.1

omit [Complete K] in
theorem eventually_base {A : Ω.Sub κ} (a : F.const A) : ∀ᶠ c in faithful j, c.dom (j A) ∧ c.σ (j A) = c.base A :=
  (eventually_keeps Set.countable_empty (On.mono (exists_on (j A)).choose_spec.2 (by simp))).mono fun _ h => ⟨h.1, h.2.2 A a rfl⟩

omit [Complete K] in
theorem exists_marks {q : Copy j → Prop} (h : ∀ᶠ c in faithful j, q c) : ∃ p : ℕ → Mark K, ∀ c, (∀ n, c.Keeps (p n)) → q c := by
  obtain ⟨s, a, c, l⟩ := mem_countableGenerate_iff.1 h
  have : Nonempty (Mark K) := ⟨⟨(⊤ : K.Sub (Fin 0)), Set.countable_empty, by simp⟩⟩
  choose! p e using a
  obtain ⟨f, k⟩ := Set.countable_iff_exists_subset_range.1 c
  exact ⟨p ∘ f, fun c h => l fun t m => by obtain ⟨n, rfl⟩ := k m; exact (e m).le (h n)⟩

omit [Complete Ω] [Complete K] in
theorem on_iff {k : SubField Ω} (σ : PartialFieldEmb k K) {A : Ω.Sub κ} (a : k A) : On U (σ A) ↔ On U A := by
  obtain ⟨A, rfl⟩ := k.exists_incl a; exact σ.toSitedFieldEmbedding.on_iff.trans k.incl.on_iff.symm

def Match (R : F.Over j) (Z : R.N.Sub κ) (Z' : ∀ c : Copy j, c.R.N.Sub κ) : Prop := ∃ X, R.emb X = Z ∧ ∀ᶠ c in faithful j, c.R.emb (c.σ X) = Z' c

namespace Match
variable {R : F.Over j} {Y Z : R.N.Sub κ} {Y' Z' : ∀ c : Copy j, c.R.N.Sub κ} {T T' : Frame Ω G P} {ψ : Cell G} {f : R.N.Map Unit Unit}
  {f' : ∀ c : Copy j, c.R.N.Map Unit Unit}

theorem congr (h : Match R Y Y') (a : Y = Z) (b : ∀ c, Y' c = Z' c) : Match R Z Z' := a ▸ funext b ▸ h

theorem rational {A : Ω.Sub κ} (a : F.const A) : Match R (R.hom.emb A) (·.R.hom.emb A) :=
  ⟨_, (R.comm a).symm, (eventually_base a).mono fun c d => by rw [d.2]; exact (c.R.comm a).symm⟩

theorem inf : Match R Y Y' → Match R Z Z' → Match R (Y ⊓ Z) fun c => Y' c ⊓ Z' c
  | ⟨A, a, p⟩, ⟨B, b, q⟩ => ⟨A ⊓ B, by simp [a, b], by filter_upwards [p, q, eventually_dom A, eventually_dom B] with c p q a b; simp [c.σ.map_inf a b, p, q]⟩

theorem sup : Match R Y Y' → Match R Z Z' → Match R (Y ⊔ Z) fun c => Y' c ⊔ Z' c
  | ⟨A, a, p⟩, ⟨B, b, q⟩ => ⟨A ⊔ B, by simp [a, b], by filter_upwards [p, q, eventually_dom A, eventually_dom B] with c p q a b; simp [c.σ.map_sup a b, p, q]⟩

theorem map (f : Mat κ μ) : Match R Y Y' → Match R (Y.map f) fun c => (Y' c).map f
  | ⟨A, a, p⟩ => ⟨A.map f, by simp [a], by filter_upwards [p, eventually_dom A] with c p a; simp [c.σ.map_map f a, p]⟩

theorem comap (f : Mat μ κ) : Match R Y Y' → Match R (Y.comap f) fun c => (Y' c).comap f
  | ⟨A, a, p⟩ => ⟨A.comap f, by simp [a], by filter_upwards [p, eventually_dom A] with c p a; simp [c.σ.map_comap f a, p]⟩

theorem finset {Y : ι → R.N.Sub κ} {Y' : ∀ c : Copy j, ι → c.R.N.Sub κ} (h : ∀ i, Match R (Y i) (Y' · i)) (s : Finset ι) :
    Match R (s.inf Y) (fun c => s.inf (Y' c)) ∧ Match R (s.sup Y) fun c => s.sup (Y' c) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨⟨⊤, by simp⟩, ⊥, by simp⟩
  | cons a s _ ih => simpa only [Finset.inf_cons, Finset.sup_cons] using ⟨(h a).inf ih.1, (h a).sup ih.2⟩

theorem le (h : Match R Y Y') (k : Match R Z Z') (l : Y ≤ Z) : ∀ᶠ c in faithful j, Y' c ≤ Z' c := by
  obtain ⟨A, rfl, p⟩ := h; obtain ⟨B, rfl, q⟩ := k
  filter_upwards [p, q, eventually_dom A, eventually_dom B] with c p q a b using p ▸ q ▸ c.R.emb.mono (c.σ.mono a b (R.emb.le_iff.1 l))

theorem eq (h : Match R Y Y') (k : Match R Z Z') (l : Y = Z) : ∀ᶠ c in faithful j, Y' c = Z' c := by
  filter_upwards [h.le k l.le, k.le h l.ge] with c using le_antisymm

theorem rk_eq (h : Match R Y Y') : ∀ᶠ c in faithful j, rk (Y' c) = rk Y := by
  obtain ⟨A, rfl, p⟩ := h; filter_upwards [p, eventually_dom A] with c p a; simp [← p, c.σ.rk_eq a]

theorem const (h : Match R Y Y') : ∀ᶠ c in faithful j, c.R.ground.const (Y' c) := h.choose_spec.2.mono fun c e => c.R.const_eq.ge ⟨_, trivial, e⟩

theorem off (h : Match R Y Y') (u : U.Countable) (o : On Uᶜ Y) : ∀ᶠ c in faithful j, On Uᶜ (Y' c) := by
  obtain ⟨A, rfl, p⟩ := h; filter_upwards [p, eventually_keeps u (R.emb.on_iff.1 o)] with c p a using p ▸ c.R.emb.on a.2.1

theorem «exists» (h : R.ground.const Y) : ∃ Y', Match R Y Y' := let ⟨X, _, e⟩ := R.const_eq.le h; ⟨_, X, e, .of_forall fun _ => rfl⟩

theorem exists_map (h : R.ground.const f.graph) : ∃ f' : ∀ c : Copy j, c.R.N.Map Unit Unit, Match R f.graph fun c => (f' c).graph := by
  refine ⟨fun c => c.R.emb.onMap (c.σ.onMap (R.emb.invOn.onMap f)), (R.emb.invOn.onMap f).graph, ?_,
    (eventually_dom (R.emb.invOn.onMap f).graph).mono fun c d => by rw [← c.σ.graph_onMap d]; exact Hom.map_graph ..⟩
  obtain ⟨X, -, e⟩ := R.const_eq.le h
  rw [R.emb.invOn.graph_onMap (R.const_eq.le h), ← e]; simp

theorem image {A A'} (h : Match R f.graph fun c => (f' c).graph) (k : Match R A A') : Match R (f.image A) fun c => (f' c).image (A' c) :=
  have e {N : Lin} (f : N.Map Unit Unit) (A) : (f.graph ⊓ A.comap .fst).map .snd = f.image A := by
    unfold Lin.Map.image relImage; congr 1; ext; simp [and_comm]
  ((h.inf (k.comap .fst)).map .snd).congr (e ..) fun _ => e ..

theorem image_sub {A A'} {p : R.N.Map Unit Unit} {p' : ∀ c : Copy j, c.R.N.Map Unit Unit} (h : Match R f.graph fun c => (f' c).graph)
    (q : Match R p.graph fun c => (p' c).graph) (k : Match R A A') : Match R ((f - p).image A) fun c => (f' c - p' c).image (A' c) :=
  have e {N : Lin} (f p : N.Map Unit Unit) (A : N.Sub Unit) : ((f.graph.comap (.pull (Sum.map id .inl)) ⊓ p.graph.comap (.pull (Sum.map id .inr)) ⊓
      A.comap .fst : N.Sub (Unit ⊕ Unit ⊕ Unit))).map (.pull (.inr <| .inl ·) - .pull (.inr <| .inr ·)) = (f - p).image A := by
    ext y; rw [Lin.Map.mem_image, Lin.Sub.mem_map]
    exact ⟨fun ⟨x, m, e⟩ => ⟨(x <| .inl ·), by simp_all [Lin.Map.mem_graph]⟩, fun ⟨x, m, e⟩ => ⟨Sum.elim x (Sum.elim (f x) (p x)), by simp_all [Lin.Map.mem_graph]⟩⟩
  ((((h.comap _).inf (q.comap _)).inf (k.comap _)).map _).congr (e ..) fun _ => e ..

theorem space (m : T ∈ F.frames) : Match R (R.hom.frame T).space fun c => (c.R.hom.frame T).space :=
  (rational (F.const_space m)).congr (R.hom.map_space m) fun c => c.R.hom.map_space m

theorem tuple (M : Tuple Ω G P ι) (m) : Match R (M.map R.hom m).space fun c => (M.map c.R.hom m).space := (finset (fun i => space (m i)) _).1

theorem D (m : T ∈ F.frames) (m' : T' ∈ F.frames) (d : Disjoint T.sites T'.sites) (a : S.Fits T ψ) (b : S.Fits T' ψ) :
    Match R ((R.hom.frame T).D (R.hom.frame T') ψ) fun c => (c.R.hom.frame T).D (c.R.hom.frame T') ψ := by
  simpa only [Variety.Ground.Hom.map_D _ m m' d a b, Scaling.one_app] using rational (R := R) (F.const_D m m' d a b)

theorem le_rk_block {T : ι → Frame Ω G P} (m : ∀ i, T i ∈ F.frames) (w : ∀ i, S.Fits (T i) ψ) {X X'} (h : Match R X X')
    (l : ∀ x, δ ≤ rk (Frame.block (R.hom.frame ∘ T) (fun _ => ψ) x ⊓ X)) : ∀ᶠ c in faithful j, ∀ x, δ ≤ rk (Frame.block (c.R.hom.frame ∘ T) (fun _ => ψ) x ⊓ X' c) := by
  suffices ∀ ε > 0, ∀ᶠ c in faithful j, ∀ x, δ ≤ rk (Frame.block (c.R.hom.frame ∘ T) (fun _ => ψ) x ⊓ X' c) + ε from
    (eventually_countable_forall.2 fun n : ℕ => this (1 / (n + 1)) (by positivity)).mono fun c h x => le_of_forall_pos_le_add fun ε e =>
      (exists_nat_one_div_lt e).elim fun n l => by linarith [h n x]
  intro ε e
  obtain ⟨C, k⟩ := R.X.rk_diagonals_inf (T := R.hom.frame ∘ T) fun i => ((R.fits_iff (m i)).2 (w i)).toWide
  obtain ⟨U, u, o⟩ := exists_on X
  obtain ⟨W, r, q, d⟩ := F.exists_frame_off (u.union (Set.countable_iUnion fun i => (T i).countable))
    (w := fun _ => max (C / ε) (‖S.bound • ψ.peak‖ + 1)) fun _ => by positivity
  simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right] at d
  replace o := On.mono o d.1.subset_compl_left
  have v (i) : S.Fits W ψ := ⟨F.subset r, (w i).small, fun a => by rw [q]; exact le_max_of_le_right (by linarith [Width.le_norm (S.bound • ψ.peak) a])⟩
  have n (i) := F.const_D r (m i) (d.2 i) (v i) (w i)
  have t {N : Lin} [Tensor N] [Complete N] {b : PartialFieldEmb F.const N} (R : F.Over b) :
      R.hom.emb (W.diagonals T fun _ => ψ) = (R.hom.frame W).diagonals (R.hom.frame ∘ T) fun _ => ψ := by
    simp [Frame.diagonals, R.hom.emb.map_pi n, fun i => R.hom.map_D r (m i) (d.2 i) (v i) (w i)]
  have z := (rational (Class.pi _ n)).congr (t R) (t ·.R)
  filter_upwards [(z.inf h).rk_eq, h.off W.countable o, (space (R := R) r).rk_eq] with c x o' y p
  obtain ⟨_, k'⟩ := c.R.X.rk_diagonals_inf (T := c.R.hom.frame ∘ T) fun i => ((c.R.fits_iff (m i)).2 (w i)).toWide
  have a := (k' _ (c.R.ground.subset (c.R.hom.mem r)) (fun i => (c.R.hom.disjoint r (m i)).2 (d.2 i)) _ (c.R.hom.sites_eq r ▸ o')).1
  have b := (k _ (R.ground.subset (R.hom.mem r)) (fun i => (R.hom.disjoint r (m i)).2 (d.2 i)) _ (R.hom.sites_eq r ▸ o)).2
  rw [x, y] at a
  have := R.X.nonempty
  have s : C / (R.hom.frame W).width.least ≤ ε := by rw [div_le_comm₀ (Frame.width_pos _).least e]; simp [R.hom.width_eq r, q]
  linarith [le_ciInf l, ciInf_le (f := fun y => rk (Frame.block (c.R.hom.frame ∘ T) (fun _ => ψ) y ⊓ X' c)) ⟨0, by simp [lowerBounds]⟩ p]

theorem leaks {M : Tuple Ω G P ι} {m i} (m' : T' ∈ F.frames) (w : S.Fits (M.frame i) ψ) (w' : S.Fits T' ψ) {A A'} (h : Match R f.graph fun c => (f' c).graph)
    (a : Match R A A') (o : On M.sitesᶜ A) (l : (R.hom.frame (M.frame i)).Leaks (R.hom.frame T') f (A ⊓ (M.map R.hom m).space) ψ δ) :
    ∀ᶠ c in faithful j, (c.R.hom.frame (M.frame i)).Leaks (c.R.hom.frame T') (f' c) (A' c ⊓ (M.map c.R.hom m).space) ψ δ := by
  have key {N : Lin} [Tensor N] [Complete N] {b : PartialFieldEmb F.const N} (R : F.Over b) (f : R.N.Map Unit Unit) {Z} (x) (o : On (M.frame i).sitesᶜ Z) :
      exc (f.image (Z ⊓ (R.hom.frame (M.frame i)).space ⊓ (R.hom.frame (M.frame i)).K x ψ)) ((R.hom.frame T').K x ψ) =
        rk Z * ((M.frame i).unit * (G.vol (M.frame i).width - ψ.area)) -
          rk (Frame.block (R.hom.frame ∘ ![M.frame i, T']) (fun _ => ψ) x ⊓ (f.graph ⊓ Z.comap .fst).comap (.pull (Sum.elim (0, ·) (1, ·)))) := by
    rw [← R.hom.sites_eq (m i)] at o
    rw [inf_assoc, inf_eq_right.2 (Frame.K_le ..), Cycle.excess_image_eq_rank_sub, (On.indep_compl (Frame.on_K _ x ψ) o).symm.rk_inf, R.X.rk_K ((R.fits_iff (m i)).2 w),
      ← rk_map_eq (f := .pull (0, ·)) (X := Frame.block _ _ _ ⊓ _), ← R.hom.unit_eq (m i), R.hom.width_eq (m i)]
    · congr 2; · simp
      ext v; simp only [Lin.Sub.mem_map, Lin.Sub.mem_inf, Frame.block, Lin.Sub.mem_comap, Lin.Sub.mem_pi, Fin.forall_fin_two, Lin.Map.mem_graph, Mat.pull_app]
      refine ⟨fun a => ⟨fun p => ![v, f v] p.1 p.2, by simp_all⟩, ?_⟩
      rintro ⟨v, a, rfl⟩; simp_all
    · intro v a e
      simp only [Lin.Sub.mem_inf, Lin.Sub.mem_comap, Lin.Map.mem_graph, Mat.pull_app, Sum.elim_inl, Sum.elim_inr] at a e
      ext ⟨i, u⟩; fin_cases i
      exacts [congrFun e u, (congrFun a.2.1 u).symm.trans (by simp [e])]
  obtain ⟨X, u, e, k⟩ := (M.map R.hom m).exists_rest i
  obtain ⟨X', x⟩ := «exists» (k _ fun _ => R.ground.const_space (R.hom.mem (m _)))
  replace u : On (M.frame i).sitesᶜ (A ⊓ X) := Class.inf _ (On.mono o (by simpa using M.subset_sites i)) (On.mono u fun _ h => R.hom.sites_eq (m i) ▸ h.2)
  replace l (p) := l p
  simp only [e, ← inf_assoc, Tuple.map_frame, key R f _ u, sub_le_comm (c := δ)] at l
  filter_upwards [le_rk_block (Fin.forall_fin_two.2 ⟨m i, m'⟩) (Fin.forall_fin_two.2 ⟨w, w'⟩) ((h.inf ((a.inf x).comap _)).comap _) l,
    (tuple M m).eq (x.inf (space (m i))) e, (a.inf x).off (M.frame i).countable u, (a.inf x).rk_eq] with c l e u r p
  rw [e, ← inf_assoc, key c.R _ p u, r]; exact sub_le_comm.1 (l p)

theorem splitting {T : Stop Ω G P ι} {m X X' cells} (x : Match R X X') (w : ∀ i, S.Fits (T.frame i) (T.cell i))
    (s : (T.sheaf R.hom m X).Splitting R.ground v ε cells) (fr : ∀ i, s.M.frame i ∈ R.hom.frame '' F.frames ∧ s.M'.frame i ∈ R.hom.frame '' F.frames)
    (r : R.hom.emb.range s.C ∧ R.hom.emb.range s.C' ∧ R.hom.emb.range s.φ.graph) :
    ∀ᶠ c in faithful j, Nonempty ((T.sheaf c.R.hom m (X' c)).Splitting c.R.ground v ε cells) := by
  have back {N : Tuple R.N G R.Q ι} (h : ∀ i, N.frame i ∈ R.hom.frame '' F.frames) : ∃ (M : Tuple Ω G P ι) (m : _), M.map R.hom m = N := by
    choose M m e using h
    exact ⟨⟨M, fun a b n => (R.hom.disjoint (m a) (m b)).1 (by simpa only [e] using N.disjoint n)⟩, m, Tuple.ext (funext e)⟩
  have off := s.off; have off' := s.off'
  obtain ⟨M, M', _, _, φ, p, V, apart, lies, within, fits, const, pos, rk_le, onto, into, fixes, lφ, lp⟩ := s
  obtain ⟨M, a, rfl⟩ := back (N := M) fun i => (fr i).1; obtain ⟨M', a', rfl⟩ := back (N := M') fun i => (fr i).2
  obtain ⟨⟨C, c, rfl⟩, ⟨C', c', rfl⟩, Φ, k, e⟩ : R.hom.emb.range _ ∧ R.hom.emb.range _ ∧ R.hom.emb.range φ.graph := by dsimp only at r; exact r
  dsimp only at off off'; clear r fr
  obtain ⟨φ', hφ⟩ := exists_map const.2.2.1; obtain ⟨p', hp⟩ := exists_map const.2.2.2
  simp only [Tuple.map_frame, R.fits_iff (a _), R.fits_iff (a' _)] at fits lφ lp
  have t := tuple (R := R) T.toTuple m
  have null {M : Tuple Ω G P ι} {a} (o : (T.sheaf R.hom m X).LiesOn (M.map R.hom a).sitesᶜ) (f : ∀ i, S.Fits (M.frame i) (T.cell i)) :
      Match R ((T.sheaf R.hom m X).null (M.map R.hom a) id 1) fun c => (T.sheaf c.R.hom m (X' c)).null (M.map c.R.hom a) id 1 := by
    simp only [Sheaf.null_id]
    exact ((t.inf (tuple M a)).inf x).sup (finset (fun i => (t.inf (tuple M a)).inf (D (a i) (m i) ((R.hom.disjoint (a i) (m i)).1 (o.disjoint i i)) (f i) (w i))) _).2
  have hC := rational (R := R) c; have hC' := rational (R := R) c'
  obtain ⟨U, u, o, o', oφ, sub⟩ : ∃ U : Set Site, U.Countable ∧ On U C ∧ On U C' ∧ On U Φ ∧ M.sites ∪ M'.sites ⊆ U := by
    obtain ⟨_, u₁, _⟩ := exists_on C; obtain ⟨_, u₂, _⟩ := exists_on C'; obtain ⟨_, u₃, _⟩ := exists_on Φ
    exact ⟨_, ((u₁.union u₂).union u₃).union (M.countable.union M'.countable), On.inl (On.inl (On.inl ‹_›)), On.inl (On.inl (On.inr ‹_›)),
      On.inl (On.inr ‹_›), Set.subset_union_right⟩
  simp only [Tuple.map_sites, ← e, on_iff _ c, on_iff _ c', on_iff _ k] at lies
  have oC : On M.sitesᶜ (R.hom.emb C) := R.hom.emb.on c (On.mono lies.2.1 fun _ h => h.2)
  have all {q : Copy j → ι → Cell G → Prop} (h : ∀ i, ∀ ψ ∈ cells, S.Fits (M.frame i) ψ → S.Fits (M'.frame i) ψ → ∀ᶠ c in faithful j, q c i ψ) :
      ∀ᶠ c in faithful j, ∀ i, ∀ ψ ∈ cells, c.R.X.Fits (c.R.hom.frame (M.frame i)) ψ → c.R.X.Fits (c.R.hom.frame (M'.frame i)) ψ → q c i ψ := by
    simpa only [Variety.Ground.Over.fits_iff _ (a _), Variety.Ground.Over.fits_iff _ (a' _), eventually_all, eventually_all_finset, eventually_imp_distrib_left] using h
  rw [inf_right_comm (R.hom.emb C)] at lp
  filter_upwards [x.off (u.mono (Set.inter_subset_right (s := V))) (On.mono apart.rel (by simp)), hφ.eq (rational k) e.symm, hp.const,
    (hφ.image (hC.inf (tuple M a))).eq (hC'.inf (tuple M' a')) onto, (hp.image ((hC.inf (tuple M a)).inf t)).le (hC'.inf (null off' fun i => (fits i).2)) into,
    (hφ.image_sub hp (hC.inf (null off fun i => (fits i).1))).rk_eq,
    all fun i ψ n f f' => hφ.leaks (m := a) (a' i) f f' hC oC fun y => lφ i y ψ n f f',
    all fun i ψ n f f' => hp.leaks (m := a) (a' i) f f' (hC.inf t) (Class.inf _ oC (by simpa only [Tuple.map_sites] using off.space)) fun y => lp i y ψ n f f']
    with n rel eφ cp onto into same lφ lp
  have wi {M : Tuple Ω G P ι} {a} (h : (M.map R.hom a).Within R.ground v) : (M.map n.R.hom a).Within n.R.ground v :=
    ⟨fun i => n.R.hom.mem (a i), fun i => by simpa only [Tuple.map_frame, Variety.Ground.Hom.width_eq _ (a i)] using h.width i⟩
  refine ⟨M.map _ a, M'.map _ a', _, _, φ' n, p' n, V ∩ U, ⟨fun i => ?_, rel⟩, ?_, ⟨wi within.1, wi within.2⟩,
    fun i => ⟨(n.R.fits_iff (a i)).2 (fits i).1, (n.R.fits_iff (a' i)).2 (fits i).2⟩, ⟨n.R.hom.const c, n.R.hom.const c', eφ ▸ n.R.hom.const k, cp⟩,
    ?_, ?_, onto, into, same.trans_le (by simpa only [Tuple.map_unit, PartialRankEmbedding.rk_eq _ c'] using fixes), fun i y ψ q f f' => ?_, fun i y ψ q f f' => ?_⟩
  · exact ((n.R.hom.sites_eq (m i)).trans (R.hom.sites_eq (m i)).symm).trans_subset ((apart.frame i).trans (by simp))
  · simp only [Tuple.map_sites, eφ, on_iff _ c, on_iff _ c', on_iff _ k, Set.inter_sdiff_right_comm]
    exact ⟨Set.subset_inter lies.1 sub, On.inter lies.2.1 o, On.inter lies.2.2.1 o', On.inter lies.2.2.2 oφ⟩
  · simpa only [PartialRankEmbedding.rk_eq _ c'] using pos
  · simpa only [PartialRankEmbedding.rk_eq _ c, PartialRankEmbedding.rk_eq _ c', Tuple.map_unit] using rk_le
  · simpa only [PartialRankEmbedding.rk_eq _ c', Tuple.map_unit, Tuple.map_frame] using lφ i ψ q f f' y
  · rw [inf_right_comm (n.R.hom.emb C)]; simpa only [PartialRankEmbedding.rk_eq _ c', Tuple.map_unit, Tuple.map_frame] using lp i ψ q f f' y

end Match

variable (G ι) in
def size (v : ℝ) : ℝ := max v (max 1 (Descent.exists_rational_splitting G ι v).choose)

theorem le_size : v ≤ size G ι v := le_max_left ..
theorem one_le_size : 1 ≤ size G ι v := by simp [size]

theorem eventually_isBundle [S.Smooth] {R : F.Over j} {T : Stop Ω G P ι} {m X} (b : (T.sheaf R.hom m (R.emb X)).IsBundle R.ground v) :
    ∀ᶠ c in faithful j, (T.sheaf c.R.hom m (c.R.emb (c.σ X))).IsBundle c.R.ground (size G ι v) := by
  obtain ⟨D, u, d⟩ := Cell.exists_countable G
  have := u.to_subtype
  have w (i) := (R.fits_iff (m i)).1 (b.fits i)
  have (n : ℕ) (cells : Finset D) := ((Descent.exists_rational_splitting G ι v).choose_spec (R.hom.image_le R.like.bound_eq.ge) b (1 / (n + 1)) (by positivity)
    (cells.map (.subtype _))).elim fun s r => Match.splitting (X' := fun c => c.R.emb (c.σ X)) ⟨X, rfl, .of_forall fun _ => rfl⟩ w s r.1 r.2
  simp only [← eventually_countable_forall] at this
  refine this.mono fun c s => ⟨⟨fun i => c.R.hom.mem (m i), fun i => ?_⟩, fun i => (c.R.fits_iff (m i)).2 (w i),
    c.R.const_eq.ge (c.R.emb.range_self _), fun ε e cells => (Sheaf.split_of_dense d s e cells).map (·.mono (.refl _) (le_max_of_le_right (le_max_right ..))),
    fun i => by simpa only [Tuple.map_frame, Variety.Ground.Hom.width_eq _ (m i), R.like.bound_eq, c.R.like.bound_eq] using b.spare i⟩
  simpa only [Tuple.map_frame, Variety.Ground.Hom.width_eq _ (m i)] using (b.within.mono le_rfl (le_size (G := G) (ι := ι))).width i

end Cyc
end SteinbergForms
