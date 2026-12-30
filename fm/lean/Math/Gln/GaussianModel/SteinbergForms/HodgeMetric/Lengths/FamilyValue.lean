import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.Defs

noncomputable section

namespace SteinbergForms.Cover.Lengths
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub HodgeMetricFramesVote
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {ι κ μ : Type} {U : Set Site} {s : Equiv.Perm Site}
set_option linter.unusedSectionVars false

variable (Y) in
def gaussValueMap [Finite ι] [Finite κ] (g : Matrix κ ι (Y.Pt → Bop K)) : K.Map ι κ := ev (g.map fun a (_ : Unit) => Y.gauss.value a) ()

section
variable [Fintype ι] [Fintype κ] [Fintype μ] {g : Matrix κ ι (Y.Pt → Bop K)} (Φ : Formula Y Y.sites ι) (Ψ : Formula Y Y.sites κ)

theorem gaussValueMap_apply (x k) : gaussValueMap Y g x k = ∑ i, Bop.val (Y.gauss.value (g k i)) (fun _ => x i) () := ev_apply ..

theorem ev_smul {P : Type} (g : Matrix κ ι (P → Bop K)) (y) : ev (g.map (s • ·)) y = (perm s).onMap (ev g y) := by
  rw [← toMap_eq, ← toMap_eq, Bop.perm_toMap]; rfl

theorem gaussValueMap_map_smul (m : ∀ k i, g k i ∈ all Y Y.sites) (f : ∀ t ∈ Y.sites, s t = t) : gaussValueMap Y (g.map (s • ·)) = (perm s).onMap (gaussValueMap Y g) := by
  rw [gaussValueMap, gaussValueMap, ← ev_smul]; congr 1; ext k i : 2; exact Y.gauss.value_perm (m k i).1.choose_spec (m k i).2 f

theorem rk_range_gaussValueMap (m : ∀ k i, g k i ∈ all Y Y.sites) : rk (gaussValueMap Y g).range = Y.gauss.mean fun y => rk (ev g y).range := by
  let f : Matrix κ ι (Y.ringOff Y.sites) := fun k i => ⟨g k i, m k i⟩
  obtain ⟨S, c, o⟩ := Y.exists_sites fun p : κ × ι => (m p.1 p.2).1
  obtain ⟨r, u, w, a, b, h⟩ := FilledFibreForms.exists_pack K ι κ (Y.countable.union c)
  let p := ∑ i, Y.constOff (u i) ((a i).mono (by simp)) * ∑ j, f i j * Y.constOff (w j) ((b j).mono (by simp))
  have e (ρ : FilledFibreForms.Rep Y.toFrames) : rk (Bop.toMap (f.map ρ.φ)).range = r * (ρ.φ p).rank := by
    rw [← FilledFibreForms.rk_columns_top, (h (f := f.map ρ.φ) (Class.top _) fun i j => ρ.on (o (i, j))).2]; simp [Bop.rank, p, ρ.const]
  simp only [gaussValueMap, ← toMap_eq]
  refine (e (.jets Y.gauss 0)).trans (.trans ?_ (Weight.congr _ fun y => e (.point y)).symm)
  rw [Weight.const_mul]; exact congrArg _ (Y.gauss.rank_value p.2.1.choose_spec p.2.2)

def solve : K.Sub ι := (gaussValueMap Y Φ.f).preimage (gaussValueMap Y Φ.h).range

theorem mem_solve {x} : x ∈ solve Φ ↔ Φ.Holds (fun a v => Bop.val (Y.gauss.value a) (fun _ => v) ()) x := by
  rw [solve, Lin.Map.mem_preimage, ← neg_mem_iff]
  simp only [Lin.Map.mem_image, Lin.Sub.mem_top, true_and, eq_neg_iff_add_eq_zero, funext_iff, Pi.add_apply, gaussValueMap_apply, Formula.Holds, Pi.zero_apply]
  exact exists_congr fun _ => forall_congr' fun _ => by rw [add_comm]

theorem value_neg_one : Y.gauss.value (-1) = -1 := (map_neg (FilledFibreForms.Rep.jets Y.gauss 0).φ 1).trans (by rw [_root_.map_one])

theorem solve_pull (m) : solve (Φ.pull Ψ (g := g) m) = solve Φ ⊓ (gaussValueMap Y g).preimage (solve Ψ) := by
  ext x; rw [mem_solve, Formula.holds_pull _ _ (by simp)]
  simp [← mem_solve, add_neg_eq_zero, ← gaussValueMap_apply, ← funext_iff, value_neg_one]

theorem solve_push (m) : solve (Φ.push Ψ (g := g) m) = solve Ψ ⊔ (gaussValueMap Y g).image (solve Φ) := by
  ext x; rw [mem_solve, Formula.holds_push _ _ (by simp), sup_comm, Lin.Sub.mem_sup]
  simp only [Lin.Map.mem_image, exists_exists_and_eq_and]
  simp [← mem_solve, neg_add_eq_zero, funext_iff, eq_comm (a := x _), value_neg_one, gaussValueMap_apply]

theorem rk_solve : rk (solve Φ) = Y.gauss.mean fun y => rk (Φ.sub y) := by
  have b := rk_range_gaussValueMap (g := .fromCols Φ.f Φ.h) fun m => Sum.forall.2 ⟨Φ.f_mem m, Φ.h_mem m⟩
  have c (y) : (ev (.fromCols Φ.f Φ.h) y).range = (ev Φ.f y).range ⊔ (ev Φ.h y).range := by rw [← range_copair]; congr 1; ext; simp
  have d : (gaussValueMap Y (.fromCols Φ.f Φ.h)).range = (gaussValueMap Y Φ.f).range ⊔ (gaussValueMap Y Φ.h).range := by rw [← range_copair]; congr 1; ext; simp [gaussValueMap_apply]
  simp only [c, d] at b
  simp [solve, Formula.sub, Lin.Map.rk_preimage, exc, rk_range_gaussValueMap Φ.h_mem, b]

end

variable [Finite ι] [Finite κ] [Finite μ] {A B : Y.Pt → K.Sub ι} {C : Y.Pt → K.Sub κ} {X X' : K.Sub ι} {Z : K.Sub κ} {g : Matrix κ ι (Y.Pt → Bop K)}
attribute [local instance] Fintype.ofFinite

variable (Y) in
def Reads (A : Y.Pt → K.Sub ι) (X : K.Sub ι) : Prop :=
  ∀ ε > 0, ∃ Φ : Formula Y Y.sites ι, (Y.gauss.mean fun y => dist (Φ.sub y) (A y)) + dist (solve Φ) X ≤ ε

theorem exists_mat (f : Mat ι κ) : ∃ g : Matrix κ ι _, (∀ k i, g k i ∈ all Y Y.sites) ∧ ev g = (fun _ => .ofMat f) ∧ gaussValueMap Y g = .ofMat f := by
  refine ⟨_, fun _ _ => intCast_mem (all Y Y.sites) _, ev_mat f, .trans ?_ (congrFun (ev_mat f) ())⟩
  refine congrArg (ev · ()) (Matrix.ext fun k i => ?_)
  exact funext fun _ => map_intCast (FilledFibreForms.Rep.jets Y.gauss 0).φ (f.row k i)

namespace Reads

theorem of_near (h : ∀ ε > 0, ∃ B Z, Reads Y B Z ∧ (Y.gauss.mean fun y => dist (B y) (A y)) + dist Z X ≤ ε) : Reads Y A X := fun ε p => by
  obtain ⟨B, Z, h, l⟩ := h _ (half_pos p)
  refine (h _ (half_pos p)).imp fun Φ k => ?_
  grw [Y.gauss.mean.mono fun y => dist_triangle (Φ.sub y) (B y) (A y), Weight.map_add, dist_triangle _ Z X]; linarith

protected theorem top : Reads Y (fun _ => ⊤) (⊤ : K.Sub ι) := fun _ p =>
  ⟨.top, by simp [p.le, show solve (.top : Formula Y _ ι) = ⊤ from top_unique fun _ _ => (mem_solve _).2 ⟨0, nofun⟩]⟩

protected theorem bot : Reads Y (fun _ => ⊥) (⊥ : K.Sub ι) := fun _ p => ⟨.bot, by simp [p.le, rk_solve]⟩

theorem pull (a : Reads Y A X) (c : Reads Y C Z) (m : ∀ k i, g k i ∈ all Y Y.sites) :
    Reads Y (fun y => A y ⊓ (ev g y).preimage (C y)) (X ⊓ (gaussValueMap Y g).preimage Z) := fun ε p => by
  obtain ⟨Φ, a⟩ := a _ (half_pos p)
  obtain ⟨Ψ, c⟩ := c _ (half_pos p)
  have l (f : K.Map ι κ) (a b c d) : dist (a ⊓ f.preimage b) (c ⊓ f.preimage d) ≤ dist a c + dist b d := by grw [dist_inf_inf, f.dist_preimage_le]
  use Φ.pull Ψ m
  simp only [Formula.sub_pull, solve_pull]
  grw [Y.gauss.mean.mono fun y => l (ev g y) (Φ.sub y) (Ψ.sub y) (A y) (C y), Weight.map_add, l]; linarith

theorem image (a : Reads Y A X) (m : ∀ k i, g k i ∈ all Y Y.sites) : Reads Y (fun y => (ev g y).image (A y)) ((gaussValueMap Y g).image X) := fun ε p => by
  obtain ⟨Φ, a⟩ := a _ p
  use Φ.push .bot m
  simp only [Formula.sub_push, solve_push, Formula.sub_bot, show solve (.bot : Formula Y _ κ) = ⊥ from rk_eq_zero.1 (by simp [rk_solve]), bot_sup_eq]
  grw [Y.gauss.mean.mono fun y => (ev g y).dist_image_le (Φ.sub y) (A y), Lin.Map.dist_image_le, a]

protected theorem inf (a : Reads Y A X) (b : Reads Y B X') : Reads Y (fun y => A y ⊓ B y) (X ⊓ X') := by
  obtain ⟨g, m, e⟩ := exists_mat (Y := Y) (1 : Mat ι ι); simpa [e] using a.pull b m

protected theorem comap (a : Reads Y A X) (f : Mat κ ι) : Reads Y (fun y => (A y).comap f) (X.comap f) := by
  obtain ⟨g, m, e⟩ := exists_mat (Y := Y) f; simpa [e] using Reads.top.pull a m

protected theorem map (a : Reads Y A X) (f : Mat ι κ) : Reads Y (fun y => (A y).map f) (X.map f) := by
  obtain ⟨g, m, e⟩ := exists_mat (Y := Y) f; simpa [e] using a.image m

protected theorem prod (a : Reads Y A X) (c : Reads Y C Z) : Reads Y (fun y => (A y).prod (C y)) (X.prod Z) := (a.comap _).inf (c.comap _)

protected theorem sup (a : Reads Y A X) (b : Reads Y B X') : Reads Y (fun y => A y ⊔ B y) (X ⊔ X') := by
  simpa only [Lin.Sub.sup_eq_map] using (a.prod b).map _

protected theorem relImage {R Θ} (r : Reads Y R (Θ : K.Sub (ι ⊕ κ))) (a : Reads Y A X) : Reads Y (fun y => (R y).relImage (A y)) (Θ.relImage X) :=
  ((a.comap _).inf r).map _

protected theorem finsetSup {I : Type*} {A : I → _} {X : I → K.Sub ι} (h : ∀ i, Reads Y (A i) (X i)) (s : Finset I) :
    Reads Y (fun y => s.sup (A · y)) (s.sup X) := by
  induction s using Finset.cons_induction with
  | empty => exact .bot
  | cons i s _ k => simpa using (h i).sup k

protected theorem finsetInf {I : Type*} {A : I → _} {X : I → K.Sub ι} (h : ∀ i, Reads Y (A i) (X i)) (s : Finset I) :
    Reads Y (fun y => s.inf (A · y)) (s.inf X) := by
  induction s using Finset.cons_induction with
  | empty => exact .top
  | cons i s _ k => simpa using (h i).inf k

protected theorem pow {A X} (a : Reads Y A X) : Reads Y (fun y => (A y).pow ι) (Lin.Sub.pow ι X) := .finsetInf (fun _ => a.comap _) _

theorem rk_eq (a : Reads Y A X) : rk X = Y.gauss.mean fun y => rk (A y) := eq_of_forall_dist_le fun ε p => by
  obtain ⟨Φ, a⟩ := a ε p
  grw [dist_triangle_left _ _ (rk (solve Φ)), Real.dist_eq, abs_rk_sub_le, rk_solve, Real.dist_eq, Y.gauss.mean.abs_sub_le,
    Y.gauss.mean.mono fun y => abs_rk_sub_le (Φ.sub y) (A y)]
  linarith

theorem excess_eq_gauss_mean (a : Reads Y A X) (b : Reads Y B X') : exc X X' = Y.gauss.mean fun y => exc (A y) (B y) := by
  simp only [exc, Weight.map_sub, (a.sup b).rk_eq, b.rk_eq]

theorem dist_eq (a : Reads Y A X) (b : Reads Y B X') : dist X X' = Y.gauss.mean fun y => dist (A y) (B y) := by
  simp only [dist_eq_excess_add_excess, Weight.map_add, a.excess_eq_gauss_mean b, b.excess_eq_gauss_mean a]

theorem le_of_tendsto (a : Reads Y A X) (b : Reads Y B X') (t : Tendsto (fun y => exc (A y) (B y)) Y.gauss.mean.ae (𝓝 0)) : X ≤ X' :=
  excess_eq_zero₂.1 (by rw [a.excess_eq_gauss_mean b, Weight.eq_of_tendsto _ t, mul_zero])

theorem mono (a : Reads Y A X) (b : Reads Y B X') (l : ∀ y, A y ≤ B y) : X ≤ X' := a.le_of_tendsto b (by simp [excess_eq_zero₂.2 (l _)])

theorem unique (a : Reads Y A X) (b : Reads Y A X') : X = X' := (a.mono b (by simp)).antisymm (b.mono a (by simp))

protected theorem congr (a : Reads Y A X) (e : ∀ᶠ y in Y.gauss.mean.ae, A y = B y) : Reads Y B X := of_near fun _ p =>
  ⟨A, X, a, by rw [Weight.congr_ae (g := fun _ => 0) _ (e.mono fun _ => dist_eq_zero.2)]; simp [p.le]⟩

protected theorem perm (a : Reads Y A X) (f : ∀ t ∈ Y.sites, s t = t) : Reads Y (fun y => perm s (A y)) (perm s X) := fun ε p => by
  obtain ⟨Φ, a⟩ := a ε p
  have m {a} (m : a ∈ all Y Y.sites) : s • a ∈ all Y Y.sites := ⟨m.1.imp fun _ => Y.perm_mem s, m.2.perm f⟩
  let _ := Φ.hidden; let _ := Φ.rows
  refine ⟨⟨Φ.κ, Φ.μ, Φ.f.map (s • ·), Φ.h.map (s • ·), fun _ _ => m (Φ.f_mem ..), fun _ _ => m (Φ.h_mem ..)⟩, ?_⟩
  simpa only [Formula.sub, solve, ev_smul, gaussValueMap_map_smul Φ.f_mem f, gaussValueMap_map_smul Φ.h_mem f, ← (perm s).dist_eq (Lin.Map.preimage (ev Φ.f _) _),
    ← (perm s).dist_eq (Lin.Map.preimage (gaussValueMap Y Φ.f) _), Hom.map_preimage, Hom.map_image, Lax.map_top] using a

theorem on (a : Reads Y A X) (u : U.Countable) (o : ∀ y, On U (A y)) : On (Y.sites ∪ U) X := (on_iff (Y.countable.union u)).2 fun s f =>
  .symm (a.unique (by simpa only [On.fixed (o _) fun t m => f t (.inr m)] using a.perm fun t m => f t (.inl m)))

protected theorem const (o : On Y.sitesᶜ X) : Reads Y (fun _ => X) X := by
  obtain ⟨f, e⟩ := FilledFibreForms.exists_act_ball (M := lat X) (.of_le inf_le_right)
  obtain ⟨c, rfl⟩ := FilledFibreForms.exists_toMap (f := f) (e ▸ .of_le inf_le_right)
  obtain ⟨s, fix, o⟩ := Maass.exists_perm_off Y.countable o (Bop.toMap c).graph
  have r : ((perm s).onMap (Bop.toMap c)).range = X := by simpa [fix] using congr(perm s (span $e))
  rw [Hom.map_graph] at o
  rw [Bop.perm_toMap] at o r
  generalize c.map _ = c at o r
  have k {P : Type} (y : P) : ev (c.map fun c _ => c) y = Bop.toMap c := (toMap_eq ..).symm
  replace o := on_ev.1 (k () ▸ o)
  have q : gaussValueMap Y (c.map fun c _ => c) = Bop.toMap c := by
    rw [← k (), gaussValueMap]; congr 1; ext i j : 2; exact Y.gauss.value_const (o i j)
  simpa only [k, q, r] using Reads.top.image (Y := Y) (g := c.map fun c _ => c) fun i j => ⟨⟨0, Y.const_mem _⟩, fun _ => o i j⟩

protected theorem ratio {c f} (m : c ∈ all Y Y.sites) (k : f ∈ all Y Y.sites) :
    Reads Y (fun y => ratio (c y) (f y)) (ratio (Y.gauss.value c) (Y.gauss.value f)) := by
  convert Reads.top.image (Y := Y) (g := .of fun (i : Unit ⊕ Unit) (_ : Unit) => i.elim (fun _ => c) fun _ => f) (by simp [m, k]) <;>
    refine congrArg Lin.Map.range ?_ <;> ext x (_ | _) <;> simp [gaussValueMap]

end Reads

variable (Y) in
def value (A : Y.Pt → K.Sub ι) : K.Sub ι := Classical.epsilon (Reads Y A)

theorem Reads.value_eq (a : Reads Y A X) : value Y A = X := (Classical.epsilon_spec (p := Reads Y A) ⟨X, a⟩).unique a

theorem reads_of_near (h : ∀ ε > 0, ∃ B Z, Reads Y B Z ∧ (Y.gauss.mean fun y => dist (B y) (A y)) ≤ ε) : Reads Y A (value Y A) := by
  choose B Z r d using fun k : ℕ => h (1 / (k + 1)) (by positivity)
  have t := squeeze_zero (fun _ => Weight.nonneg _ fun _ => dist_nonneg) d tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨X, l⟩ := cauchySeq_tendsto_of_complete (u := Z) <| cauchySeq_iff_tendsto_dist_atTop_0.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun p => by grw [(r _).dist_eq (r _), Y.gauss.mean.mono fun y => dist_triangle_right (B p.1 y) (B p.2 y) (A y), Weight.map_add])
    (by simpa [prod_atTop_atTop_eq] using (t.comp tendsto_fst).add (t.comp tendsto_snd))
  have k : Reads Y A X := .of_near fun ε p => have ⟨k, h⟩ := ((t.add (tendsto_iff_dist_tendsto_zero.1 l)).eventually_le_const (by simpa using p)).exists; ⟨_, _, r k, h⟩
  rwa [k.value_eq]

theorem exists_range (a : Approx Y {Y.gauss.mean} A) (u : U.Countable) (d : Disjoint Y.sites U) (o : ∀ y, On U (A y)) {ε} (p : 0 < ε) :
    ∃ (κ : Type) (_ : Finite κ) (g : Matrix ι κ _), (∀ i k, g i k ∈ all Y Y.sites) ∧ (Y.gauss.mean fun y => dist (ev g y).range (A y)) ≤ ε := by
  obtain ⟨_, κ, _, g, m, l⟩ := a.spanned p
  obtain ⟨S, c, q⟩ := Y.exists_sites fun p : ι × κ => ⟨_, m p.1 p.2⟩
  obtain ⟨s, fix, d⟩ := exists_perm_disjoint u c Y.countable d
  refine ⟨κ, inferInstance, g.map (s • ·), fun i k => ⟨⟨_, Y.perm_mem s (m i k)⟩, off_smul (q (i, k)) d⟩, (Weight.congr _ fun y => ?_).trans_le l⟩
  rw [← (perm s).dist_eq (Bop.toMap _).range, On.fixed (o y) fix]; simp [ev_smul, toMap_eq]

theorem _root_.SteinbergForms.HodgeMetricFramesVote.Approx.reads (a : Approx Y {Y.gauss.mean} A) (u : U.Countable) (d : Disjoint Y.sites U) (o : ∀ y, On U (A y)) :
    Reads Y A (value Y A) := reads_of_near fun _ p => have ⟨_, _, _, m, l⟩ := exists_range a u d o p; ⟨_, _, Reads.top.image m, l⟩

variable (Y) in
def sections (D : Filling.Divisor n) (A : Y.Pt → K.Sub Unit) : K.Sub (Fin (Y.dim D)) := Y.frame D ⊓ ⨅ F, (Y.gauss.jet D F).preimage ((value Y A).pow _)

end Lengths

namespace Mapped
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling Lin.Sub Lengths

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Γ P ι : Type} [Group Γ] {G : DimGroup} [MulAction G P]
  [Finite ι] {V : Variety K G P} {T : Y.Toric Γ} {v : V.Var} (φ : Mapped T v) {X : K.Sub ι} {U : Set Site} {M : Frame K G P}

theorem reads (h : (v.field.toClass ⊓ On Y.sitesᶜ) X) : Reads Y (φ.emb · X) (value Y (φ.emb · X)) :=
  have ⟨_, l, u, o⟩ := On.exists_countable h.2
  have := Fintype.ofFinite ι
  HodgeMetricFramesVote.Approx.reads (.of_near (fun _ p => ⟨_, φ.approx h.1, by simp [p.le]⟩) φ.ae_le) u (Set.subset_compl_iff_disjoint_left.1 l) fun y => (φ.emb y).on h.1 o

def val : PartialRankEmbedding (v.field.toClass ⊓ On Y.sitesᶜ) K where
  toFun X := value Y (φ.emb · X)
  map_inf a b := by simpa only [(φ.emb _).map_inf a.1 b.1] using ((φ.reads a).inf (φ.reads b)).value_eq
  map_map f _ a := by simpa only [(φ.emb _).map_map f a.1] using ((φ.reads a).map f).value_eq
  map_comap f _ a := by simpa only [(φ.emb _).map_comap f a.1] using ((φ.reads a).comap f).value_eq
  rk_eq a := by simp [(φ.reads a).rk_eq, (φ.emb _).rk_eq a.1]

theorem reads_val (h : (v.field.toClass ⊓ On Y.sitesᶜ) X) : Reads Y (φ.emb · X) (φ.val X) := φ.reads h

theorem val_const (c : v.const X) (o : On Y.sitesᶜ X) : φ.val X = X :=
  (φ.reads_val ⟨v.const_le c, o⟩).unique (by simpa only [φ.emb_const _ c] using Reads.const o)

theorem on_val (h : (v.field.toClass ⊓ On Y.sitesᶜ) X) (o : On U X) : On (Y.sites ∪ U) (φ.val X) :=
  have ⟨_, l, u, o⟩ := On.exists_countable o
  On.mono ((φ.reads h).on u fun y => (φ.emb y).on h.1 o) (by gcongr)

theorem reads_K (m : M ∈ v.frames) (d : Disjoint Y.sites M.sites) (ψ) : Reads Y (fun y => M.K (φ.pt y) ψ) (φ.val (M.K v.pt ψ)) :=
  (φ.reads_val ⟨v.field_K m ψ, On.compl (M.on_K ..) d⟩).congr (φ.chow.generic.mono fun _ g => φ.emb_K g m ψ)

end SteinbergForms.Cover.Mapped
