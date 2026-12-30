import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.AnalyticConvergence
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.Domination
import Gln.GaussianModel.SteinbergForms.Local.RationalLines.Defs
import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.LimitConfigurations
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.Expressions
import Gln.GaussianModel.SteinbergForms.Theta.KernelFormula

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Bop Filter Topology SteinbergForms.Sheets SteinbergForms.Theta
open SteinbergForms.Filling.Chow (Margins weak HasFlatMinorants IsGauge)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒦 : Ultrafilter ℕ} {α β ι κ μ J A : Type} [Finite ι] [Finite κ] [Finite μ]
  {ε δ θ : ℝ}

structure Analytic (a : ℕ → Local.Problem σ J Disc) : Prop where
  int (k y j) : Local.IsInt ((a k).mat y j)
  margins (θ : ℝ) : ∀ᶠ k in atTop, ∀ j, Margins (polys k) (weak (polys k)) θ ((a k).mat · j)

abbrev Circle.IsLimit (x : Circle K 𝒦) (a : ℕ → Local.Problem σ J Disc) (u : ℚ_[ℓ]) :=
  Local.IsLimit x.P.V fun m : ℕ × x.P.J => (a m.1).mat (toDisc (u • x.F.pt m))

abbrev join [Fintype β] [DecidableEq β] (a : β → ℕ → Local.Problem σ J Disc) (k : ℕ) : Local.Problem σ (β × J) Disc :=
  ⟨_, _, fun y => Local.tensor fun b => (a b k).mat y⟩

abbrev select (a : ℕ → Local.Problem σ J Disc) (q : α → J) (k : ℕ) : Local.Problem σ α Disc := ⟨(a k).Col, _, fun y j => (a k).mat y (q j)⟩

theorem Analytic.select {a : ℕ → Local.Problem σ J Disc} (h : Analytic a) (q : α → J) : Analytic (select a q) :=
  ⟨fun _ _ _ => h.int .., fun θ => (h.margins θ).mono fun _ h _ => h _⟩

theorem Analytic.join [Fintype β] [DecidableEq β] {a : β → ℕ → Local.Problem σ J Disc} (h : ∀ b, Analytic (a b)) : Analytic (join a) := by
  have int (k y) (j : β × J) := ((h j.1).int k y j.2).onFactor (κ := fun b => (a b k).Col)
  refine ⟨int, fun θ => (eventually_all.2 fun b => (h b).margins θ).mono fun k h ⟨b, j⟩ => ⟨fun _ => int .., fun i u v => ?_, fun ε p => ?_⟩⟩
  · simp only [Local.tensor, Local.onFactor, Matrix.of_apply]
    split_ifs; exacts [(h b j).mem i _ _, zero_mem _]
  obtain ⟨U, m, h⟩ := (h b j).slow ε p
  refine ⟨U, m, h.mono fun i ⟨E, c, h⟩ => ⟨E ×ˢ .univ, ?_, fun p m v s n d u e => ?_⟩⟩
  · grw [Fintype.card_congr (Equiv.piSplitAt b fun b => (a b k).Col i), Finset.card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, c, mul_assoc,
      Finset.card_univ]
  · simp only [Local.tensor] at d ⊢
    rw [Local.Lengths.onFactor_mulVec]
    exact h p m _ s ((pi_norm_comp_le v _).trans n) (Local.Lengths.approxKernel_onFactor_iff.1 d _) _ (by simpa using e)

theorem tensor_part [Countable β] (c : β → Config K J) (b) : (c b).Equiv ((Config.tensor c).comap (b, ·)) := by
  obtain ⟨g, -, e⟩ := Config.exists_tensor c
  exact e ▸ ((c b).equiv_move (g b)).symm.trans (Config.equiv_of_ker rfl)

theorem isLimit_part [Fintype β] [DecidableEq β] {a : β → ℕ → Local.Problem σ J Disc} (h : ∀ b, Analytic (a b)) {x : Circle K 𝒦} {u C}
    (l : x.IsLimit (join a) u C) (b) : x.IsLimit (a b) u (C.comap (b, ·)) := by
  have e (b) : ∃ c, x.IsLimit (a b) u c := Local.exists_isLimit ..
  choose c k using e
  exact Local.IsLimit.of_equiv (k b) ((tensor_part c b).trans (((Local.IsLimit.tensor k fun _ b _ => (h b).int ..).equiv l).comap _))

variable (K J ι) in
abbrev Formula := Expr (⊤ : Class K) (fun _ : J => Unit) ι

abbrev Formula.push (e : Formula K ι α) (q : α → J) : Formula K ι J := ⟨e.α, fun a => q (e.g a), e.K, trivial⟩

theorem Formula.exists_sup (e e' : Formula K ι J) : ∃ p : Formula K ι J, ∀ {L : Lin} (φ : PHom ⊤ L) A, p.eval φ A = e.eval φ A ⊔ e'.eval φ A :=
  let ⟨p, k⟩ := e.exists_prod e'; (p.exists_map (.fst + .snd)).imp fun _ h _ _ _ => by rw [h, k, Lin.Sub.sup_eq_map]

variable {I : Type} {𝒳 : I → Circle K 𝒦}

variable (σ 𝒳) in
def Gives (R : ∀ x : I, (𝒳 x).P.V.K.Sub ι → Prop) : Prop :=
  ∃ (J : Type) (_ : Nonempty J) (a : ℕ → Local.Problem σ J Disc) (e : Formula K ι J) (S : Set Site), S.Countable ∧ Analytic a ∧
    ∀ᶠ u in 𝓝 1, ∀ x C, (𝒳 x).IsLimit a u C → Disjoint C.sites S → R x (e.eval ((𝒳 x).P.diag.toHom.toPHom _) C.ker)

namespace Gives
variable {R R' : ∀ x : I, (𝒳 x).P.V.K.Sub ι → Prop} {Q : ∀ x : I, (𝒳 x).P.V.K.Sub κ → Prop} (h : Gives σ 𝒳 R)
include h

theorem mono (l : ∀ x X, R x X → R' x X) : Gives σ 𝒳 R' :=
  let ⟨J, n, a, e, S, c, m, h⟩ := h; ⟨J, n, a, e, S, c, m, h.mono fun _ h x C k d => l _ _ (h x C k d)⟩

theorem op (f : ∀ x : I, (𝒳 x).P.V.K.Sub ι → (𝒳 x).P.V.K.Sub κ)
    (k : ∀ J (e : Formula K ι J), ∃ e' : Formula K κ J, ∀ x A, e'.eval ((𝒳 x).P.diag.toHom.toPHom _) A = f x (e.eval ((𝒳 x).P.diag.toHom.toPHom _) A))
    (l : ∀ x X, R x X → Q x (f x X)) : Gives σ 𝒳 Q :=
  let ⟨J, n, a, e, S, c, m, h⟩ := h; let ⟨e', eq⟩ := k J e; ⟨J, n, a, e', S, c, m, h.mono fun _ h x C k d => eq .. ▸ l _ _ (h x C k d)⟩

theorem map (f : GaussianFoundations.Mat ι κ) : (∀ x X, R x X → Q x (X.map f)) → Gives σ 𝒳 Q := h.op _ fun _ e => (e.exists_map f).imp fun _ h _ _ => h _ _

theorem inf_const (Y : K.Sub ι) : (∀ x X, R x X → R' x (X ⊓ (𝒳 x).P.diag Y)) → Gives σ 𝒳 R' := h.op _ fun J e =>
  let ⟨c, k⟩ := Expr.exists_const (C := ⊤) (fun _ : J => Unit) (X := Y) trivial; (e.exists_inf c).imp fun _ h _ _ => by rw [h, k]; rfl

theorem op₂ {T : ∀ x : I, (𝒳 x).P.V.K.Sub μ → Prop} (h' : Gives σ 𝒳 Q) (f : ∀ {L : Lin}, L.Sub ι → L.Sub κ → L.Sub μ)
    (k : ∀ J (e : Formula K ι J) (e' : Formula K κ J), ∃ p : Formula K μ J, ∀ {L : Lin} (φ : PHom ⊤ L) A, p.eval φ A = f (e.eval φ A) (e'.eval φ A))
    (l : ∀ x X Y, R x X → Q x Y → T x (f X Y)) : Gives σ 𝒳 T := by
  obtain ⟨J, ⟨j⟩, a, e, S, c, m, h⟩ := h
  obtain ⟨J', ⟨j'⟩, a', e', S', c', m', h'⟩ := h'
  obtain ⟨p, eq⟩ := k (Bool × J × J') (e.push (true, ·, j')) (e'.push (false, j, ·))
  obtain ⟨b, e0, e1⟩ : ∃ b : Bool → ℕ → Local.Problem σ (J × J') Disc, b false = select a' Prod.snd ∧ b true = select a Prod.fst := ⟨Bool.rec _ _, rfl, rfl⟩
  have an : ∀ i, Analytic (b i) := by rw [Bool.forall_bool, e0, e1]; exact ⟨m'.select _, m.select _⟩
  refine ⟨_, ⟨true, j, j'⟩, _, p, _, c.union c', .join an, ?_⟩
  filter_upwards [h, h'] with u h h' x C k d
  rw [Set.disjoint_union_right] at d
  have parts := isLimit_part an k
  rw [Bool.forall_bool, e0, e1] at parts
  rw [eq]
  exact l _ _ _ (h x (C.comap (true, ·, j')) (fun _ _ q => parts.2 (q ·, j')) d.1) (h' x (C.comap (false, j, ·)) (fun _ _ q => parts.1 (j, q ·)) d.2)

theorem sup {T : ∀ x : I, (𝒳 x).P.V.K.Sub ι → Prop} (h' : Gives σ 𝒳 R') : (∀ x X Y, R x X → R' x Y → T x (X ⊔ Y)) → Gives σ 𝒳 T :=
  h.op₂ h' (· ⊔ ·) fun _ => Formula.exists_sup

end Gives

theorem gives_step [Finite α] {a : ℕ → Local.Problem σ (Option α) Disc} (h : Analytic a) (Y : α → K.Sub Unit) (N : ℕ) [NeZero N] {c : ∀ x : I, _}
    (l : ∀ᶠ u in 𝓝 1, ∀ x : I, (𝒳 x).IsLimit a u (c x)) :
    Gives σ 𝒳 fun x Z => (∀ B, (∀ S, (∀ j, On S ((𝒳 x).P.diag (Y j))) → On S B) → (c x).Fills ((𝒳 x).P.diag <| Y ·) B → B ≤ Z) ∧ exc Z ((c x).span ((𝒳 x).P.diag <| Y ·)) ≤ (1 - (c x).mass) ^ N := by
  obtain ⟨S, s, o⟩ := exists_on_family Y
  have inf {β : Type} (F : Finset β) (e : β → Formula K Unit (Fin N × Option α)) :
      ∃ p : Formula K Unit _, ∀ {L : Lin} (φ : PHom ⊤ L) A, p.eval φ A = F.inf fun b => (e b).eval φ A := by
    induction F using Finset.cons_induction with
    | empty => simpa using Expr.exists_const (C := (⊤ : Class K)) (fun _ : Fin N × Option α => Unit) (κ := Unit) (X := ⊤) trivial
    | cons b F _ h => obtain ⟨p, k⟩ := h; simpa [k] using (e b).exists_inf p
  choose sup hs using Formula.exists_sup (K := K) (ι := Unit) (J := Fin N × Option α)
  choose inf hi using @inf
  choose gen hg using Expr.exists_gen (⊤ : Class K) fun _ : Fin N × Option α => Unit
  choose con hc using fun a => Expr.exists_const (C := ⊤) (fun _ : Fin N × Option α => Unit) (X := Y a) trivial
  have := Fintype.ofFinite α
  refine ⟨_, inferInstance, _, inf .univ fun b => sup (inf .univ fun j => sup (gen (b, some j)) (con j)) (gen (b, none)), S, s, .join fun _ : Fin N => h,
    l.mono fun u l x C k d => ?_⟩
  have eq (b) := Local.IsLimit.equiv (l x) (isLimit_part (fun _ => h) k b)
  have on (j) := (𝒳 x).P.diag.on (o j)
  have off (b : Fin N) : (C.comap (b, ·)).Off ((𝒳 x).P.diag <| Y ·) := Config.off_of_disjoint d on
  have jets (b) : (C.comap (b, ·)).jets ((𝒳 x).P.diag <| Y ·) = (Finset.univ.inf fun j => C.ker (b, some j) ⊔ (𝒳 x).P.diag.toHom.toPHom ⊤ (Y j)) ⊔ C.ker (b, none) := by
    unfold Config.jets; congr 1; ext; simp
  simp only [hs, hi, hg, hc, ← jets]
  have Z := (c x).on_span on
  refine ⟨fun B oB f => Finset.le_inf fun b _ => ((off b).fills_iff (On.mono (oB S on) d.subset_compl_left)).1 (((eq b).fills_iff _).1 f), ?_⟩
  have le (F : Finset (Fin N)) : (F.inf fun b => (C.comap (b, ·)).jets ((𝒳 x).P.diag <| Y ·)) ≤ (c x).span ((𝒳 x).P.diag <| Y ·) ⊔ F.inf (C.ker ⟨·, none⟩) := by
    induction F using Finset.cons_induction with
    | empty => simp
    | cons b F _ h =>
      rw [Finset.inf_cons, Finset.inf_cons, sup_inf_indep (On.indep Z (C.on _) d.symm) (On.indep Z (Finset.inf_induction (Class.top _) (fun _ a _ => Class.inf _ a) fun _ _ => C.on _) d.symm)]
      exact inf_le_inf (by rw [sup_comm, (eq b).span_eq]; exact (off b).jets_le) h
  obtain ⟨g, cop, -⟩ := exists_copies ℕ Set.countable_empty (c x).countable Set.countable_empty (Set.empty_disjoint _)
  have count := ((Config.Apart.equiv_tensor (c := fun _ : Fin N => c x) (g := (g ·)) fun _ _ n => cop.pairwise (Fin.val_injective.ne n)).trans
    ((Local.IsLimit.tensor (fun _ => l x) fun _ _ _ => h.int ..).equiv k)) (fun b : Fin N => (b, none)) fun _ => ⊥
  rw [Config.count_eq fun _ => Class.bot _, Config.count_eq fun _ => Class.bot _] at count
  rw [Config.mass, sub_sub_cancel, ← rk_power cop ((c x).on none)]
  grw [le, excess_sup_le₂, excess_self₃, zero_add, excess_le_rk₂]
  apply le_of_eq
  convert count.symm using 2 <;> ext <;> simp [power, Fin.forall_iff]

variable (σ 𝒳) in
def Algebraic (X : ∀ x : I, (𝒳 x).P.V.K.Sub ι) : Prop := ∀ ε > 0, Gives σ 𝒳 fun x Z => dist Z (X x) ≤ ε

theorem algebraic_value (p : Pattern K A) {f : ∀ x : I, Family (𝒳 x).P.V.K A} {d c} (c0 : 0 < c) (r : ∀ x, (p.map (𝒳 x).P.diag).Regular (f x) d c)
    (h : ∀ w > 0, ∃ a : ℕ → Local.Problem σ _ Disc, Analytic a ∧ ∀ᶠ u in 𝓝 1, ∀ x : I, (𝒳 x).IsLimit a u (f x w)) :
    Algebraic σ 𝒳 fun x => (p.map (𝒳 x).P.diag).value (f x) := fun ε e => by
  have q := div_pos e three_pos
  obtain ⟨n, b, z⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).eventually_le_const q).and (eventually_ne_atTop 0)).exists
  have := NeZero.mk z
  have := p.slack_pos
  obtain ⟨ν, v⟩ := exists_between (show 0 < c * (p.slack / n) by positivity)
  obtain ⟨N, small⟩ := exists_pow_lt_of_lt_one (x := ε / 3 / n) (by positivity) (sub_lt_self 1 (Pattern.leastMass_pos (p := p) (d := d) c0 v.1))
  let B (j : ℝ) (s : Finset (Fin n)) (x : I) := s.sup fun k => (p.map (𝒳 x).P.diag).step (f x) (p.slack * ((k + j) / n)) ⊓ (𝒳 x).P.diag (p.slots n k)
  have one (k) : Gives σ 𝒳 fun x Z => B 0 {k} x ≤ Z ∧ exc Z (B 2 {k} x) ≤ ε / 3 / n := by
    obtain ⟨a, m, l⟩ := h _ (add_pos p.degree_pos (Pattern.param_pos (p := p) k))
    let q (a : Option (Fin p.n)) := a.elim (p.probe, ν) fun a => (p.site a, p.order a - p.param k)
    have step := gives_step (m.select q) p.mark (N + 1) (c := fun x => (f x (p.degree + p.param k)).comap q) (l.mono fun u l x => Local.IsLimit.comap (l x) q)
    refine step.inf_const (p.slots n k) fun x Z ⟨lo, hi⟩ => ?_
    simp only [B, Finset.sup_singleton, add_zero]
    refine ⟨inf_le_inf_right _ (lo _ (fun _ o => Pattern.on_step _ o _) ((r x).fills_slot v k)), (excess_inf_right_le ..).trans ((excess_mono₃ le_rfl ((r x).span_slot v k)).trans (hi.trans ?_))⟩
    refine (pow_le_pow_of_le_one (sub_nonneg.2 (Config.mass_le_one _)) (by simp) N.le_succ).trans ?_
    exact (pow_le_pow_left₀ (sub_nonneg.2 (Config.mass_le_one _)) (sub_le_sub_left ((r x).leastMass_le v k) 1) N).trans small.le
  have all (s : Finset (Fin n)) (h : s.Nonempty) : Gives σ 𝒳 fun x Z => B 0 s x ≤ Z ∧ exc Z (B 2 s x) ≤ s.card * (ε / 3 / n) := by
    induction h using Finset.Nonempty.cons_induction with
    | singleton k => simpa using one k
    | cons k s _ _ h =>
      refine (one k).sup h fun x X Y a b => ?_
      simp only [B, Finset.sup_singleton, Finset.sup_cons, Finset.card_cons, Nat.cast_succ] at a b ⊢
      exact ⟨sup_le_sup a.1 b.1, (excess_sup_sup ..).trans (by linarith)⟩
  refine (all _ Finset.univ_nonempty).mono fun x Z ⟨lo, hi⟩ => ?_
  have near (j) (a : 0 ≤ j) (b : j ≤ 2) : dist (B j .univ x) ((p.map (𝒳 x).P.diag).value (f x)) ≤ 4 / n :=
    le_of_eq_of_le (by congr 1; simp [B, Partition.mix, Pattern.slots]) <| (p.map (𝒳 x).P.diag).dist_mix_of_le (n := n) (x := f x)
      (I := fun k => (p.map (𝒳 x).P.diag).step (f x) (p.slack * ((k + j) / n))) (fun _ => Pattern.off_step _ _ _)
      (fun k => Pattern.step_mono _ _ (by simp only [Pattern.map_slack]; gcongr)) fun k => Pattern.step_mono _ _ (by simp only [Pattern.map_slack]; gcongr; simpa)
  rw [Finset.card_univ, Fintype.card_fin, mul_div_cancel₀ _ (by simpa)] at hi
  have a := (excess_le_dist₂ ..).trans (near 2 two_pos.le le_rfl)
  have a' := (excess_mono₃ le_rfl lo).trans ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (near 0 le_rfl two_pos.le)))
  grw [dist_eq_excess_add_excess, excess_triangle₄ Z (B 2 .univ x)]; linarith

theorem isGauge_ops {κ ρ : σ → Type} [∀ i, Fintype (κ i)] {𝒜 : Subalgebra Cl (Disc → Cl)} {𝓤} {a : Disc → ∀ i, Matrix (ρ i) (κ i) Cl} (R : Chart κ)
    (h : Margins 𝒜 𝓤 θ a) : IsGauge 𝒜 𝓤 θ R fun y => ordOp K R (Local.square (a y)) :=
  ⟨_, a, h, fun y => ⟨_, by fun_prop, rfl, fun i => by
    constructor <;> intro v s <;> rw [add_zero, Local.Lengths.approxKernel_square_iff (h.int y) (by unfold Local.small; positivity)] <;> exact id⟩⟩

theorem Gives.exists_psh [Fintype ι] [Fintype κ] {R : ∀ x : I, (𝒳 x).P.V.K.Sub (ι ⊕ κ) → Prop} (h : Gives σ 𝒳 R) : ∃ (J β : Type) (_ : Fintype J) (_ : Fintype β)
    (A : ℕ → Disc → Matrix J (β ⊕ (ι ⊕ κ)) (Bop K)) (h : IsPsh A) (m : ℕ), ∀ x (u : Near (m + 1)), R x (h.subspace (𝒳 x) u) := by
  classical
  obtain ⟨J, -, a, e, S, c, an, h⟩ := h
  have := Fintype.ofFinite e.α
  obtain ⟨v, inj, new⟩ := Site.exists_new ℕ c
  choose C full lies using fun k => Local.Lengths.exists_full K (a k).Col inj
  obtain ⟨M, n, ker⟩ : ∃ M : Matrix ((Σ _ : e.α, Unit) ⊕ (ι ⊕ κ)) _ (Bop K), (∀ i j, ‖M i j‖ ≤ 1) ∧ (toMap M).ker = e.K := by
    obtain ⟨e, m, f, a⟩ := exists_proj_act (ball 0) e.K
    obtain ⟨M, h, n⟩ := Bop.exists_toMap (f := 1 - e) ((act_sub_le ..).trans (by simp [a]))
    exact ⟨M, n, by ext x; simpa [h, sub_eq_zero] using ⟨fun h => h ▸ m x, fun h => (f x h).symm⟩⟩
  let T (k y) : (Σ _ : e.α, Unit) ⊕ (Σ _ : e.α, Unit) ⊕ (ι ⊕ κ) → Bop K := Sum.elim (fun j => Local.Lengths.ops K (C k) ((a k).mat y) (e.g j.1)) 1
  let X : Matrix ((Σ _ : e.α, Unit) ⊕ _) _ (Bop K) := .of (Sum.elim (fun j i => if i = Sum.inl j then 1 else 0) M)
  have nX (j i) : ‖X j i‖ ≤ 1 := by
    obtain j | j := j
    exacts [show ‖ite (i = .inl j) (1 : Bop K) 0‖ ≤ 1 by split <;> simp, n j i]
  have nA (k y j i) : ‖T k y j * X j i‖ ≤ 1 := Zeros.mul_le (by cases j <;> simp [T, Local.Lengths.norm_ops]) (nX ..)
  obtain ⟨Z, cZ, oZ⟩ := Bop.exists_on_family (Function.uncurry X)
  have oA (k y j i) : (T k y j * X j i).On (Set.range v ∪ Z) := .mul (by
    cases j; exacts [(on_ordOp ..).mono ((lies k).trans Set.subset_union_left), .one]) ((oZ (j, i)).mono Set.subset_union_right)
  have psh : IsPsh fun k y => .of fun j i => T k y j * X j i := ⟨nA, ⟨_, (Set.countable_range v).union cZ, oA⟩, fun t => by
    obtain _ | _ := isEmpty_or_nonempty ((Σ _ : e.α, Unit) ⊕ (ι ⊕ κ))
    · exact .of_forall fun k b _ _ => by simpa [Subsingleton.elim b fun _ _ => 0] using HasFlatMinorants.zero
    obtain ⟨w, nw, eq⟩ := exists_packed K ((Σ _ : e.α, Unit) ⊕ (ι ⊕ κ)) ((Set.countable_range v).union cZ)
    filter_upwards [an.margins t] with k mar b sub mem
    have t0 := Set.nonempty_Icc.1 ⟨_, mem (Classical.arbitrary _) (toDisc 0)⟩
    convert (Filling.Chow.subnorm_gauge (𝒜 := polys k) (𝓤 := weak (polys k)) (θ := t) (full k) (T := Sum.elim (fun _ _ => 1) fun j y => T k y j) (X := Sum.elim w fun j => ∑ i, X j i * w i)
      (w := Sum.elim (fun i y => t - b i y) fun _ _ => t) ?_ ?_ ?_ (by simp [(mem _ _).1]) t0).affine
        (Nat.cast_pos.2 (Fintype.card_pos (α := (Σ _ : e.α, Unit) ⊕ (ι ⊕ κ)))) (-(Fintype.card ((Σ _ : e.α, Unit) ⊕ (ι ⊕ κ)) * t)) using 2 with y
    · rw [eq (.of fun j i => T k y j * X j i) _ t (fun _ _ => ⟨nA .., oA ..⟩) (mem · y)]
      congr 4 <;> ext1 (_ | _) <;> simp [Finset.mul_sum, mul_assoc, -Fintype.sum_sum_type]
    · rintro (_ | j | _)
      exacts [Filling.Chow.isGauge_one (full k), isGauge_ops (C k) (mar _), Filling.Chow.isGauge_one (full k)]
    · exact Sum.forall.2 ⟨nw, fun j => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => Zeros.mul_le (nX ..) (nw _)⟩
    · exact Sum.forall.2 ⟨fun i => by simpa [neg_add_eq_sub] using (sub i).affine one_pos t, fun _ => .const _⟩⟩
  obtain ⟨m, -, h⟩ := (Metric.nhds_basis_closedBall_pow (inv_pos.2 Leaf.ell_gt_zero) Leaf.ell_inv_lt).eventually_iff.1 h
  refine ⟨_, _, _, _, _, psh, m, fun x u => ?_⟩
  convert h (mem_closedBall_iff_norm.2 (u.2.trans (pow_le_pow_of_le_one (by positivity) Leaf.ell_inv_lt.le m.le_succ))) x
    (Local.Lengths.limIn (𝒳 x).P.V (fun m : ℕ × (𝒳 x).P.J => (a m.1).mat (toDisc (u.1 • (𝒳 x).F.pt m))) fun m => lies m.1)
    (Local.Lengths.isLimit_of (fun m => Local.Lengths.realises_ops (full m.1) (lies m.1)) fun _ => rfl) (Set.disjoint_left.2 (Set.forall_mem_range.2 new))
  obtain ⟨_, eq⟩ := lim_toMap (𝒳 x).P.V (psh.sample (𝒳 x) u).toRows₂
  have rows (m) : (psh.sample (𝒳 x) u).toRows₂.map (·.1 m) = M := by ext1; exact one_mul _
  simp only [rows] at eq
  replace eq : (𝒳 x).P.diag.toHom.toPHom ⊤ e.K = (toMap (psh.value (𝒳 x) u).toRows₂).ker := by
    rw [← ker, ker_eq_comap, ker_eq_comap]; exact ((𝒳 x).P.diag.map_comap ..).trans (congrArg _ eq)
  have zero (j i) (n : i ≠ .inl j) : psh.value (𝒳 x) u (.inl j) i = 0 :=
    (congrArg (limOp (𝒳 x).P.V) (Subtype.ext (funext fun _ => by simp [IsPsh.sample, show X (.inl j) i = 0 from ite_eq_right_iff.2 (absurd · n)]))).trans (map_zero _)
  have one (j : Σ _ : e.α, Unit) : (Local.Lengths.limIn (𝒳 x).P.V (fun m : ℕ × (𝒳 x).P.J => (a m.1).mat (toDisc (u.1 • (𝒳 x).F.pt m))) fun m => lies m.1).ker (e.g j.1) =
      (psh.value (𝒳 x) u (.inl j) (.inl j)).val.ker := by
    rw [ker_eq_comap, IsPsh.value, Matrix.map_apply, graph_limOp]; simp [IsPsh.sample, show X (.inl j) (.inl j) = 1 from ite_eq_left_iff.2 (absurd rfl), T, Local.Lengths.limIn]
  simp only [Expr.eval, eq, one, IsPsh.subspace]
  generalize psh.value (𝒳 x) u = B at zero one
  have row (z j) : toMap B z (.inl j) = (B (.inl j) (.inl j)).val (fun _ => z (.inl j)) () := by
    rw [toMap_apply, Fintype.sum_eq_single (.inl j) fun i n => by simp [zero j i n]]
  have row' (z j) : toMap B z (.inr j) = toMap B.toRows₂ z j := by simp only [toMap_apply]; rfl
  ext z
  rw [Lin.Sub.mem_map_snd]
  simp [Lin.Sub.Rel, funext_iff, row, row', Unique.forall_iff, fun j => one ⟨j, ()⟩, Sigma.forall]

end SteinbergForms.Canonical.Types
