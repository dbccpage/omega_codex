import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.DiagonalLimits
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.SingleFibreTarget
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.SectionRatio
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.ThinSplitting

noncomputable section

namespace SteinbergForms.Canonical.Model.Const
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep deep_iff)
open Filling.Divisor (std)
open PairedFactors (dep)
open Cover.Rational (Ground Turns)
open Cover (Mapped)
open Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {k k₀ : SubField K} {P ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {ε θ : ℝ} {S R : Set Site}
set_option linter.unusedSectionVars false

def Steady (k : SubField K) (A : P → K.Sub ι) : Prop := ∀ S : Set Site, S.Countable → ∀ ε > 0, ∃ (κ : Type) (_ : Finite κ) (C : K.Sub κ) (R : Set Site), k C ∧ R.Countable ∧
  Disjoint S R ∧ ∀ E : Emb K K, (∀ {μ : Type} [Finite μ] {X : K.Sub μ}, On R X → E X = X) → ∀ y, dist (E (A y)) (A y) ≤ dist (E C) C + ε

theorem steady_const {X : K.Sub ι} (h : k X) : Steady k fun _ : P => X := fun _ _ _ p => ⟨_, ‹_›, X, ∅, h, by simp [p.le]⟩

theorem Steady.of_le {A : P → K.Sub ι} {B : P → K.Sub κ} {C : P → K.Sub μ} (a : Steady k A) (b : Steady k B)
    (l : ∀ (E : Emb K K) y, dist (E (C y)) (C y) ≤ dist (E (A y)) (A y) + dist (E (B y)) (B y)) : Steady k C := fun S s ε p => by
  obtain ⟨⟨_, _, X, R, x, r, d, a⟩, _, _, Y, T, y, t, e, b⟩ := And.intro (a S s _ (half_pos p)) (b S s _ (half_pos p))
  refine ⟨_, inferInstance, _, _, k.prod x y, r.union t, d.union_right e, fun E f y => ?_⟩
  rw [Lax.map_prod, dist_prod]; linarith [l E y, a E (f <| On.inl ·) y, b E (f <| On.inr ·) y]

theorem Steady.exists_turn {A : P → K.Sub ι} {g : Equiv.Perm Site} (a : Steady k A) (h : Ground k k₀) (s : S.Countable) (r : R.Countable) (d : Disjoint S R)
    (f : ∀ x ∉ S, g x = x) (p : 0 < ε) : ∃ Θ, k₀ Θ ∧ On Rᶜ Θ ∧ IsPacking Θ ∧ ∀ y, dist (turn Θ (perm g⁻¹ (A y))) (A y) ≤ ε := by
  obtain ⟨_, _, C, T, m, t, e, near⟩ := a S s _ (half_pos p)
  obtain ⟨Θ, mem, off, q, l⟩ := h.rich.exists_swap_family (X := fun _ : Unit => perm g⁻¹ C) (fun _ => h.le_old (k.perm_mem _ m)) g (r.union t)
    (fun x m => f x ((d.union_right e).notMem_of_mem_right m)) (half_pos p)
  refine ⟨Θ, mem, On.mono off (by simp), q, fun y => ?_⟩
  have := near ((turnEmb q).comp (perm g⁻¹)) (fun o => by
    rw [Emb.comp_apply, turnEmb_apply, On.fixed o fun x m => Equiv.Perm.inv_eq_iff_eq.2 (f x (e.notMem_of_mem_right m)).symm]
    exact q.pack_left (On.indep_compl (On.inr o) off)) y
  simp only [Emb.comp_apply, turnEmb_apply, perm_perm_inv] at this l; linarith [l ()]

theorem scalar_mem (h : Ground k k₀) (t) : k (scalarMap t : K.Map Unit Unit).graph := by rw [graph_scalarMap, Prevaluation.scalarRel_unit]; exact h.scalar t

variable [SteinbergRankThree.Datum]

theorem dist_symm_le (f g : Bop K) : dist (Bop.val g).graph (Bop.val f).graph.relSymm ≤ 2 * (1 - f * g).rank := by
  rw [dist_eq_two_mul_excess, rk_relSymm, Lin.Map.rk_graph, Lin.Map.rk_graph, show (Bop.val f).graph.relSymm = along (Bop.val f) ⊥ by simp [along], along_eq]
  suffices exc (Bop.val g).graph (Lin.Map.ofMat .fst - (Bop.val f).comp (.ofMat .snd)).ker ≤ (1 - f * g).rank by unfold Lin.Map.ker at this; linarith
  rw [← Lin.Map.rk_image]
  exact rk_mono (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨x ∘ .inl, trivial, by simp [Function.comp_def, Lin.Map.mem_graph.1 m]⟩))

def row {J : Type} [Fintype J] (f : J → Bop K) : K.Map J Unit := ∑ j, (Bop.val (f j)).comp (.ofMat (.pull fun _ => j))

theorem row_sub {J : Type} [Fintype J] (f : J → Bop K) (x) : sub.onMap (row f) x = ∑ j, sub.onMap (Bop.val (f j)) fun _ => x j := by simp [row]

theorem row_ball {J : Type} [Fintype J] (f : J → Bop K) : (row f).act (ball 0) = Finset.univ.sup (f · |>.lattice) := by
  ext z; rw [mem_act]; simp only [row_sub]
  refine ⟨fun ⟨x, m, e⟩ => e ▸ sum_mem fun j k => Finset.le_sup (f := (f · |>.lattice)) k ((mem_act _).2 ⟨_, mem_ball_iff.1 m j, rfl⟩), fun m => ?_⟩
  obtain ⟨y, h, rfl⟩ := FilledFibreForms.exists_sum_eq m
  choose x m e using fun j => (mem_act _).1 (h j)
  exact ⟨(x · ()), mem_ball_iff.2 m, Finset.sum_congr rfl fun j _ => e j⟩

theorem dep_row_le {J : Type} [Fintype J] {f a : Option J → Bop K} {b : K.Map Unit (Option J)} (i : ∀ j, Deep 0 (f j)) (z : Deep θ (f none * a none))
    (e : ∀ j, Bop.val (a j) = (Lin.Map.ofMat (.pull fun _ => j)).comp b) :
    dep θ (Finset.univ.sup fun j : J => (f j).lattice) (∑ j : J, f j * a j).lattice ≤ len (ball 0) (b.act (ball 0) ⊔ ball θ ⊔ sub (row f).ker) := by
  have int : (row f).act (ball 0) ≤ ball 0 := (row_ball f).trans_le (Finset.sup_le fun j _ => deep_iff.1 (i j))
  refine (PairedFactors.dep_mono (M' := (row f).act (ball 0)) (Finset.sup_le fun j _ => row_ball f ▸ Finset.le_sup_of_le (Finset.mem_univ (some j)) le_rfl) le_rfl).trans ?_
  rw [PairedFactors.dep_act int le_rfl, PairedFactors.dep_eq le_rfl]
  refine len_mono_right _ (sup_le (sup_le (le_sup_of_le_right (act_le_iff.1 ?_)) le_sup_left) (le_sup_of_le_right ?_))
  · rw [← act_comp, show (row f).comp b = Bop.val (f none * a none + ∑ j : J, f j * a j) by ext; simp [row, e, Fintype.sum_option]]
    exact (Bop.lattice_add_le ..).trans (sup_le_sup_right (deep_iff.1 z) _)
  rw [Lin.Map.ker, ← preact_sub]; exact preact_mono _ (by simp)

theorem rk_ker_row {J : Type} [Fintype J] {f : J → Bop K} {j} (h : IsUnit (f j)) : rk (row f).ker = Fintype.card J - 1 := by
  classical
  obtain ⟨g, e⟩ := h.exists_right_inv
  have onto : (row f).range = ⊤ := top_unique fun x _ => Lin.Map.mem_image.2 ⟨Pi.single j (Bop.val g x ()), trivial, by
    rw [row, Lin.Map.sum_apply, Fintype.sum_eq_single j fun _ e => by simp [e, ← Pi.zero_def]]; simpa using congr(Bop.val $e x)⟩
  exact eq_sub_of_add_eq (by simpa [onto] using (row f).rk_ker_add_range)

theorem exists_packing (h : Ground k k₀) (ι : Type) [Fintype ι] [Nonempty ι] : ∃ P : FilledFibreForms.Packing K ι ∅, ∀ i, k (Bop.val (P.u i)).graph ∧ k (Bop.val (P.w i)).graph := by
  classical
  have pos : (1 : ℝ) ≤ Nat.card ι := Nat.one_le_cast.2 Nat.card_pos
  obtain ⟨q, nq, qq, kq, r⟩ : ∃ q : Bop K, ‖q‖ ≤ 1 ∧ q * q = q ∧ k.HasMap (Bop.val q) ∧ q.rank = (Nat.card ι : ℝ)⁻¹ := by
    obtain ⟨Q, mQ, -, r⟩ := Twigs.exists_rk_off (a := Unit) h.rich Set.countable_empty (t := (Nat.card ι : ℝ)⁻¹) (by positivity) (by simpa using inv_le_one_of_one_le₀ pos)
    obtain ⟨π, m, e, rfl⟩ := SteinbergForms.Sections.exists_idem h.rich mQ
    obtain ⟨g, i, l⟩ := Canonical.exists_trim π.graph
    have mem x : x ∈ π.graph ↔ π (x (.inl ())) = x (.inr ()) := .trans (by rw [Lin.Sub.Rel, Sum.elim_comp_inl_inr]) (Laurent.Op.rel_graph (v := x ∘ .inl) (w := x ∘ .inr))
    have total : π.graph.map .fst = ⊤ := top_unique fun x _ => ⟨Sum.elim x (π ∘ x), (mem _).2 rfl, by simp⟩
    rw [← show lat (π.graph.map .fst) = (lat π.graph).map .fst from ValuedField.Hall.Neutral.unimodular (e := .id K) h.red_sup m _, total] at l
    have le : g.graph ≤ π.graph := excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (by simpa [excess_eq_rank_sub_rank_inf₂] using l))
    have eq x : g x = π ∘ x := funext fun _ => .symm (by simpa [mem] using @le (Sum.elim x (g x)) (Lin.Map.mem_graph.2 rfl))
    exact ⟨.mk g ⟨0, i⟩, Bop.norm_le_one_iff.2 i, by ext x; simpa [eq] using congr($e (x ())),
      (congrArg (fun X : K.Sub (Unit ⊕ Unit) => k X) (by ext; simp [Lin.Map.mem_graph, mem, eq, funext_iff, Unique.forall_iff])).mp (h.le m),
      .trans (congrArg rk (show g.range = π.range by ext x; simpa [eq, funext_iff] using ⟨fun ⟨y, h⟩ => ⟨_, h ()⟩, fun ⟨y, h⟩ => ⟨fun _ => y, fun _ => h⟩⟩)) r⟩
  replace r : Nat.card ι * rk (Bop.val q).range = 1 := (congrArg _ r).trans (mul_inv_cancel₀ (by positivity))
  obtain ⟨a, ka : k.HasMap _, e⟩ := h.exists_basis (ι := Unit) (X := (Bop.val q).range.pow ι) (k.pow (kq.image k.top)) (by rw [rk_pow, r]; simp)
  have range : a.range = (Bop.val q).range.pow ι := by simpa [-lat_pow] using congr(span $e)
  have inj : Function.Injective a := a.injective_iff.2 (by have := a.rk_ker_add_range; rw [range, rk_pow, r] at this; simpa using this)
  open Maass.Reduction.ValuationRanks.Valuations in
  · obtain ⟨c, int, ac⟩ := SteinbergRankThree.exists_comp_of_act_le (a := diag ι (Bop.val q)) (b := a) <| e ▸ le_lat_iff.2
      ⟨by simp +contextual [SetLike.le_def, diag_apply], by simpa using FilledFibreForms.diag_le_ball (Bop.norm_le_one_iff.1 nq) (le_refl (ball 0 : K.Mod ι))⟩
    replace ac (x) : a (c x) = _ := congr($ac x)
    have ca (x) : c (a x) = x := inj <| (ac _).trans <| funext fun i => by
      obtain ⟨y, -, h⟩ := Lin.Map.mem_image.1 (mem_pow.1 (range.le (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)) i)
      simpa [diag_apply, h] using congr(Bop.val $qq y ())
    have kc : k.HasMap c := by
      refine (congrArg (fun X : K.Sub (ι ⊕ Unit) => k X) ?_).mp (((ka.comp (.ofMat .snd)).sub ((hasMap_diag (ι := ι) kq).comp (.ofMat .fst))).preimage k.bot)
      ext; simp [sub_eq_zero, ← ac, inj.eq_iff, Lin.Map.mem_graph, eq_comm (a := c _)]
    have hu (i : ι) : SteinbergRankThree.Divisible 0 (c.comp (.ofMat (.ofEntries fun j _ => if j = i then 1 else 0) : K.Map Unit ι)) := by
      grw [SteinbergRankThree.Divisible, act_comp, act_ofMat, map_ball_le, int]
    have hw (i : ι) : SteinbergRankThree.Divisible 0 ((Lin.Map.ofMat (.pull fun _ => i)).comp a) := by
      rw [SteinbergRankThree.Divisible, act_comp, act_ofMat, e]; exact map_le_ball _ inf_le_right
    exact ⟨⟨fun i => .mk _ ⟨_, hu i⟩, fun i => .mk _ ⟨_, hw i⟩, q, fun i => Bop.norm_le_one_iff.2 (hu i), fun i => Bop.norm_le_one_iff.2 (hw i), off_empty _, off_empty _,
      fun i => by ext; simp [ac, diag_apply], fun h => by ext; simp [ac, diag_apply, h], by ext x : 2; simpa [← _root_.map_sum c, Finset.sum_fn] using ca x, r⟩,
      fun _ => ⟨kc.comp (.ofMat _), Class.HasMap.comp (.ofMat _) ka⟩⟩

variable {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {Γ : Type} [Group Γ] {G : DimGroup} [MulAction G P] {X : Variety K G P} {T : Y.Toric Γ} {v : X.Var} (φ : Mapped T v)

open Classical in
inductive PiecewiseExpression (k : SubField K) (𝒮 : Set (Set Y.Pt)) : ∀ {ι : Type} [Finite ι], (Y.Pt → K.Sub ι) → Prop
  | of {ι : Type} [Finite ι] {A : Y.Pt → K.Sub ι} : φ.Formula k A → PiecewiseExpression k 𝒮 A
  | ite {ι : Type} [Finite ι] {A B : K.Sub ι} {S} : S ∈ 𝒮 → k A → k B → PiecewiseExpression k 𝒮 fun y => if y ∈ S then A else B
  | inf {ι : Type} [Finite ι] {A B : Y.Pt → K.Sub ι} : PiecewiseExpression k 𝒮 A → PiecewiseExpression k 𝒮 B → PiecewiseExpression k 𝒮 fun y => A y ⊓ B y
  | map {ι κ : Type} [Finite ι] [Finite κ] {A : Y.Pt → K.Sub ι} (f : Mat ι κ) : PiecewiseExpression k 𝒮 A → PiecewiseExpression k 𝒮 fun y => (A y).map f
  | comap {ι κ : Type} [Finite ι] [Finite κ] {A : Y.Pt → K.Sub ι} (f : Mat κ ι) : PiecewiseExpression k 𝒮 A → PiecewiseExpression k 𝒮 fun y => (A y).comap f

variable {φ} {𝒮 : Set (Set Y.Pt)} {A : Y.Pt → K.Sub ι}

theorem formula_kernel {N} (m : N ∈ v.frames) (β) : φ.Formula k fun y => N.K (φ.pt y) β := by
  simpa only [φ.emb_K (φ.generic _) m] using Mapped.Formula.emb (φ := φ) (k := k) (v.field_K m β)

protected theorem PiecewiseExpression.perm (a : PiecewiseExpression φ k 𝒮 A) (g) : PiecewiseExpression φ k 𝒮 (perm g <| A ·) := by
  induction a with
  | of a => exact .of (a.perm g)
  | ite s a b => simpa only [apply_ite] using .ite s (k.perm_mem g a) (k.perm_mem g b)
  | inf _ _ a b => simpa using a.inf b
  | map f _ a => simpa using a.map f
  | comap f _ a => simpa using a.comap f

@[elab_as_elim] theorem PiecewiseExpression.induction {C : ∀ {ι : Type} [Finite ι], (Y.Pt → K.Sub ι) → Prop} (a : PiecewiseExpression φ k 𝒮 A)
    (ite : open Classical in ∀ {ι : Type} [Finite ι] {A B : K.Sub ι} (S : Set Y.Pt), k A → k B → C fun y => if y ∈ S then A else B)
    (emb : ∀ {ι : Type} [Finite ι] {A : K.Sub ι}, v.field A → C (φ.emb · A)) (inf : ∀ {ι : Type} [Finite ι] {A B : _ → K.Sub ι}, C A → C B → C fun y => A y ⊓ B y)
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] {A} (f : Mat ι κ), C A → C fun y => (A y).map f)
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] {A} (f : Mat ι κ), C A → C fun y => (A y).comap f) : C A := by
  induction a with
  | of a => induction a with
    | const h => simpa using ite ∅ h h
    | emb h => exact emb h
    | inf _ _ a b => exact inf a b
    | map f _ a => exact map f a
    | comap f _ a => exact comap f a
  | ite _ a b => exact ite _ a b
  | inf _ _ a b => exact inf a b
  | map f _ a => exact map f a
  | comap f _ a => exact comap f a

variable (h : φ.Contains k k₀)
include h

theorem PiecewiseExpression.mem (a : PiecewiseExpression φ k 𝒮 A) : ∃ S : Set Site, S.Countable ∧ ∀ y, (k.toClass ⊓ On S) (A y) := by
  have on {ι : Type} [Finite ι] (X : K.Sub ι) : ∀ᶠ S in Site.large, On S X := let ⟨_, c, o⟩ := GaussianFoundations.exists_on X; (Site.eventually_subset c).mono fun _ => On.mono o
  refine Site.exists_large (a.induction (C := fun A => ∀ᶠ S in Site.large, ∀ y, (k.toClass ⊓ On S) (A y)) (fun {_ _ A B} _ a b => ?_) (fun {_ _ A} m => ?_)
    (fun a b => (a.and b).mono fun _ h y => Class.inf _ (h.1 y) (h.2 y)) (fun _ a => a.mono fun _ h y => Class.map _ (h y)) fun _ a => a.mono fun _ h y => Class.comap _ (h y))
  · exact ((on A).and (on B)).mono fun _ h _ => by dsimp only; split; exacts [⟨a, h.1⟩, ⟨b, h.2⟩]
  exact (on A).mono fun _ o y => ⟨h.emb_mem y m, (φ.emb y).on m o⟩

theorem PiecewiseExpression.steady (a : PiecewiseExpression φ k 𝒮 A) : Steady k A := by
  refine a.induction (C := Steady k) (fun _ a b => (steady_const a).of_le (steady_const b) fun _ _ => by split <;> simp) (fun {ι _ A} m S s ε p => ?_)
    (fun a b => a.of_le b (by simp [dist_inf_inf])) (fun _ a => a.of_le (κ := Unit) (steady_const k.bot) (by simp [dist_map_le]))
    fun _ a => a.of_le (κ := Unit) (steady_const k.bot) (by simp [dist_comap_le])
  obtain ⟨U, u, o⟩ := GaussianFoundations.exists_on A
  obtain ⟨σ, d⟩ := Site.exists_disjoint u s
  have m' := v.field.perm_mem σ m
  obtain ⟨Θ, t, -, q, near⟩ := v.rich.exists_swap_family (X := fun _ : Unit => perm σ A) (fun _ => v.field_le_overfield_const m') σ⁻¹ Set.countable_empty (by simp) (half_pos p)
  refine ⟨_, inferInstance, packAlong ι Θ, _, k.toClass.packAlong (h.const t), u.image σ, d, fun E f y => ?_⟩
  have a : dist (turn Θ (perm σ (φ.emb y A))) (φ.emb y A) ≤ ε / 2 := by
    have z : turn _ (φ.emb y _) = φ.emb y _ := turn_value (σ := φ.emb y) (x := (φ.emb y).toPPoint) ⟨le_rfl, fun _ => rfl⟩ (v.const_le t) q m'
    rw [φ.emb_const y t, (φ.emb y).map_perm σ m] at z
    rw [z, (φ.emb y).dist_eq (show v.field (turn Θ _) from v.field.pack (v.field.packAlong (v.const_le t)) (v.field.left m')) m]; simpa using (near ()).le
  have b : dist (E (turn Θ (perm σ (φ.emb y A)))) (turn Θ (perm σ (φ.emb y A))) ≤ dist (E (packAlong ι Θ)) (packAlong ι Θ) := by
    rw [turn, Hom.map_pack, Lax.map_left, f (On.image ((φ.emb y).on m o) σ)]; unfold pack; grw [dist_map_le, dist_inf_inf]; simp
  linarith [dist_triangle4 (E (φ.emb y A)) (E (turn Θ (perm σ (φ.emb y A)))) (turn Θ (perm σ (φ.emb y A))) (φ.emb y A),
    (E.dist_eq (φ.emb y A) (turn Θ (perm σ (φ.emb y A)))).trans (dist_comm ..)]

variable (𝒮) (σ : PairedFactors.Scales)

abbrev common : Common fun _ : Unit => σ.chart Y where
  F := K
  emb _ := .id K
  scales _ := .id
  k; k₀
  ground := h.toGround
  Mem B := PiecewiseExpression φ k 𝒮 (B ())
  const_mem _ m := .of (.const m)
  inf := .inf
  map := .map
  comap := .comap
  perm g a := a.perm g
  exists_on a := (a.mem h).imp fun _ h => ⟨h.1, fun _ y => (h.2 y).2⟩
  flip {_ _ _ g _ _} a s r d f _ p := let ⟨Θ, m, o, q, l⟩ := ((a.perm g).steady h).exists_turn h.toGround s r d f p
    ⟨Θ, h.le m, o, ValuedField.Hall.Neutral.unimodular (e := .id K) h.red_sup m, q, fun _ => Y.gauss.mean.le_const fun y => by simpa using! l y⟩
  sample {_ _ B} a _ ε p := let ⟨S, c, m⟩ := a.mem h; ⟨_, Y.gauss.mean, B (), ⟨inferInstance, (m · |>.1), fun {_ _ C _ _} c s f ε p => by
    obtain ⟨Θ, m, -, q, l⟩ := ((steady_const (h.le c)).of_le (C := fun y => C.prod (B () y)) (a.steady h) (by simp [dist_prod])).exists_turn h.toGround s
      Set.countable_empty (by simp) f (half_pos p)
    simp only [← turnEmb_apply q, Lax.map_prod, dist_prod] at l
    exact ⟨Θ, m, q, by simpa [turnEmb_apply] using (Y.gauss.mean.le_const l).trans_lt (half_lt_self p)⟩, S, c, (m · |>.2)⟩,
    fun _ _ => le_add_of_nonneg_right p.le, fun _ _ _ _ _ _ => (abs_eq_zero.2 (sub_self _)).trans_le p.le⟩

variable {𝒮} {σ}

theorem near_trans {f g : Y.Pt → Bop K} {δ} (a : (common 𝒮 h σ).NearMap ε fun _ y => Bop.val (f y)) (l : 2 * Y.gauss.rank (g - f) + ε ≤ δ) :
    (common 𝒮 h σ).NearMap δ fun _ y => Bop.val (g y) :=
  (Common.Near.trans a (B := fun _ y => (Bop.val (g y)).graph) fun _ => by simp [Bop.dist_graph, Frames.List.rank, Chart.mean]).mono l

theorem near_const {f : K.Map ι κ} (m : k f.graph) : (common 𝒮 h σ).NearMap 0 fun _ _ => f := Common.Mem.near (PiecewiseExpression.of (.const m))

theorem near_row {J : Type} [Fintype J] {f : J → Y.Pt → Bop K} {e : J → ℝ} (a : ∀ j, (common 𝒮 h σ).NearMap (e j) fun _ y => Bop.val (f j y)) :
    (common 𝒮 h σ).NearMap (∑ j, e j) fun _ y => row (f · y) := by
  unfold row
  induction (Finset.univ : Finset J) using Finset.cons_induction with
  | empty => exact near_const h (Class.HasMap.zero (P := k.toClass))
  | cons j _ _ ih => simpa only [Finset.sum_cons, add_zero] using ((a j).comp (.ofMat (.pull fun _ => j))).add ih

variable (𝒮 σ)

def nearly : Nearly Y where
  Near ε f := (common 𝒮 h σ).NearMap ε fun _ y => Bop.val (f y)
  trans := near_trans h
  add a b := a.add b
  mul a b := a.comp b
  perm g a := (Common.Near.perm g a).mono le_rfl fun _ _ => by rw [Hom.map_graph]; rfl
  inverse {_ f} g a := (Common.Near.comap (.pair .snd .fst) a).trans fun _ => (Y.gauss.mean.mono fun y => dist_symm_le (f y) (g y)).trans_eq (Weight.const_mul ..)
  neg_one := (Common.NearMap.ofMat (-1)).mono le_rfl fun _ _ => by congr 1; ext; simp
  power t := near_const h (scalar_mem h.toGround t)
  packing _ := (exists_packing h.toGround _).imp fun _ m i => ⟨Common.Mem.near (.of (.const (m i).1)), Common.Mem.near (.of (.const (m i).2))⟩
  sites {_ f} := fun ⟨B, m, l⟩ => (m.mem h).imp fun _ o => ⟨o.1, fun g e => (l ()).trans' <| Y.gauss.mean.mono fun y => by
    have := dist_triangle_right (perm (g y) (Bop.val (f y)).graph) (Bop.val (f y)).graph (B () y)
    nth_rw 1 [← On.fixed (o.2 y).2 (e y), Emb.dist_eq, Hom.map_graph, ← Bop.val_perm, Bop.dist_graph] at this
    dsimp; linarith⟩
  general {J _ f θ ε} p q near := by
    have ker : (common 𝒮 h σ).Near (Fintype.card J * ε) fun _ y => (row fun j : Option J => j.elim (pw θ) f y).ker :=
      (Common.Near.comap .inl (near_row h (f := fun j : Option J => j.elim (pw θ) f) (e := (·.elim 0 fun _ => ε))
        (Option.rec (near_const h (scalar_mem h.toGround θ)) (near · |>.1)))).mono (by simp) fun _ _ => by ext; simp [Lin.Map.mem_graph, ← Pi.zero_def]
    obtain ⟨W, ⟨m, rank⟩, l⟩ := ker.exists_transverse (δ := (Fintype.card J + 1) * ε) (by linarith) p zero_le_one
    obtain ⟨b, kb, e⟩ := h.exists_basis (ι := Unit) m (by simpa)
    have int (j : Option J) : SteinbergRankThree.Divisible 0 ((Lin.Map.ofMat (.pull fun _ => j)).comp b) := by
      rw [SteinbergRankThree.Divisible, act_comp, act_ofMat, e]; exact map_le_ball _ inf_le_right
    let a (j) : Bop K := .mk _ ⟨_, int j⟩
    have full y := rk_ker_row (f := fun j : Option J => j.elim (pw θ) f y) (j := none) (Units.isUnit _)
    refine ⟨(a ·), fun j => ⟨deep_iff.2 (int _), near_const h (Class.HasMap.comp (P := k.toClass) (.ofMat _) kb)⟩,
      le_trans (Y.gauss.mean.mono (fun y => ?_) (by fun_prop) (bdd_len_of_twist θ fun _ => by simp; order)) ((l ()).trans (by simp [full]; linarith))⟩
    simpa only [e] using! dep_row_le (f := fun j : Option J => j.elim (pw θ) f y) (a := a) (b := b) (θ := θ) (Option.rec ((Deep.power θ).mono p.le) (near · |>.2 y))
      ((Deep.power θ).mul (deep_iff.2 (int _))) fun _ => rfl

theorem carries (Φ : Cover.Framed Y X φ.pt) (dim : G.m + 1 = n) (e : ∀ w : Width, w.Pos → (σ.div w : Filling.Divisor n).Ample ∧ Φ.width (Divisor.deg (σ.div w : Filling.Divisor n)) = w) :
    (common 𝒮 h σ).Carries v fun _ => ⟨_, Φ.packs dim e⟩ := fun N m =>
  ⟨N.space, fun β _ y => N.K (φ.pt y) β, h.const (v.const_space m), N.on_space, rfl, fun β => .of (formula_kernel m β), fun _ => Φ.carries dim (v.subset m)⟩

end SteinbergForms.Canonical.Model.Const
