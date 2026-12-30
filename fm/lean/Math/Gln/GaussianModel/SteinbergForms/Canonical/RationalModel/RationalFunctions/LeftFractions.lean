import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.Domain

noncomputable section

namespace SteinbergForms.Canonical.Model.Const
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep deep_iff)
open Filling.Divisor (std)
open PairedFactors (dep)
open Cover (Mapped Framed)
open Cover.Rational (Ratio exists_column gens_pow)
open Lin.Sub
open Lin.Map (mem_image mem_preimage image_le_iff)

variable {K : Lin} [Tensor K] [ValuedField K] {k k₀ : SubField K} {P J ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J] {ε τ : ℝ} {U : Set Site}
  {G : DimGroup} [MulAction G P] {V : Variety K G P} [SteinbergRankThree.Datum]
set_option linter.unusedSectionVars false

theorem rk_finsetSup_le (s : Finset J) (X : J → K.Sub ι) : rk (s.sup X) ≤ ∑ j ∈ s, rk (X j) := Finset.apply_sup_le_sum (f := rk) rk_bot (rk_sup_le _ _) s

theorem exists_left_inverse {t : K.Map Unit μ} {Q : K.Sub μ} (u : U.Countable) (oQ : On Uᶜ Q) (ot : On Uᶜ t.graph) :
    ∃ π : K.Map μ Unit, On Uᶜ π.graph ∧ Q ≤ π.ker ∧ (1 - π.comp t).range ≤ t.preimage Q := by
  obtain ⟨p, on, -, ker, range⟩ := exists_quotient oQ u
  obtain ⟨e, m, fix, -⟩ := exists_proj_act (ball 0) (p.comp t).range
  obtain ⟨c, h⟩ := exists_factor (a := e) (image_le_iff.2 fun x _ => mem_preimage.2 (m x))
  obtain ⟨g, same, off⟩ := exists_moved (Class.HasMap.comp (P := On _) on ot) u c
  replace same := Cover.Lengths.smul_graph_ext ((Hom.map_graph _).symm.trans same)
  have eq := congrArg (perm g).onMap (show (p.comp t).comp (c.comp (p.comp t)) = p.comp t from Lin.Map.ext fun x => (h _).2.trans (fix _ (mem_image.2 ⟨x, trivial, rfl⟩)))
  rw [Hom.onMap_comp, Hom.onMap_comp (g := c), same] at eq
  refine ⟨_, Class.HasMap.comp (P := On _) off on, fun x m => by simp [show p x = 0 by simpa using ker m], image_le_iff.2 fun x _ => mem_preimage.2 <| mem_preimage.2 <|
    range (mem_image.2 ⟨t (x - (perm g).onMap c (p (t x))), trivial, ?_⟩)⟩
  simp [show p (t ((perm g).onMap c (p (t x)))) = p (t x) from congr($eq x)]

def products (y : κ → K.Map Unit ι) (a : J → K.Map Unit (Option κ × μ)) : K.Map J (ι × μ) :=
  ∑ j, ∑ l, ((y l).left μ).comp ((Lin.Map.ofMat (.pull (some l, ·.2))).comp ((a j).comp (.ofMat (.pull fun _ => j))))

variable {y : κ → K.Map Unit ι} {a : J → K.Map Unit (Option κ × μ)} {M Q : K.Sub Unit}

theorem products_apply (x) : products y a x = ∑ j, ∑ l, fun q => y l (fun _ => a j (fun _ => x j) (some l, q.2)) q.1 := by ext; simp [products]

theorem products_le (oy : ∀ l, On U (y l).graph) (oQ : On Uᶜ Q) (h : ∀ l, (y l).range ≤ M.pow _) (k : ∀ j, (a j).range ≤ Q.pow _) : (products y a).range ≤ (M ⊓ Q).pow _ :=
  image_le_iff.2 fun x _ => mem_preimage.2 <| products_apply (y := y) (a := a) x ▸ sum_mem fun j _ => sum_mem fun l _ => mem_pow.2 fun q =>
    ⟨mem_pow.1 (h l (mem_image.2 ⟨_, trivial, rfl⟩)) _, by
      simpa using mem_left.1 (Cover.Rational.right_mem_left (x := fun _ => a j (fun _ => x j) (some l, q.2)) oQ (oy l)
        (mem_left.2 fun _ => mem_pow.1 (k j (mem_image.2 ⟨_, trivial, rfl⟩)) _)) q.1⟩

theorem excess_products_le_add_sum_rk {s t : K.Map Unit μ} {A : J → K.Sub _} {E : K.Map ι Unit} (F : J → Option κ → Bop K) (w : Bop K) (u : U.Countable) (oQ : On Uᶜ Q) (ot : On Uᶜ t.graph)
    (oy : ∀ l, On U (y l).graph) (oM : On U M) (oA : ∀ j, On U (A j)) (kill : M.pow ι ≤ E.ker) (first : ∀ j x, (fun m => a j x (none, m)) = s x) :
    exc ((products y a).preimage ((M ⊔ Q).pow _)) (row (F · none * w)).ker ≤ ∑ j, (dist (Bop.val w).graph ((s.copair (-t)).preimage (Q.pow μ)) + rk (t.preimage (Q.pow μ)) +
      (exc (a j).range ((A j ⊔ Q.pow _).left μ) + exc (A j) (row (F j)).ker) + ∑ l, rk (E.comp (y l) - Bop.val (F j l)).range) := by
  obtain ⟨π, on, ker, range⟩ := exists_left_inverse u (Class.pow _ oQ) ot
  replace ker {x} (m : x ∈ Q.pow μ) : π x = 0 := by simpa using ker m
  have keep {κ : Type} [Fintype κ] {A : K.Sub κ} (o : On U A) {x} (m : x ∈ (A ⊔ Q.pow κ).left μ) : (fun i => π (fun m => x (i, m)) ()) ∈ A := by
    choose a ma b mb e using fun i => mem_sup.1 (mem_left.1 m i)
    convert mem_left.1 (Cover.Rational.right_mem_left (x := fun q => a q.2 q.1) (by simpa using o) on (mem_left.2 ma)) () with i
    rw [show (fun m => x (i, m)) = (a · i) + (b · i) from funext fun m => (congrFun (e m) i).symm, _root_.map_add, ker (mem_pow.2 fun m => mem_pow.1 (mb m) i)]; simp
  have comm l (x : μ → _) i : π (fun m => y l (fun _ => x m) i) () = y l (π x) i := .symm <| congrFun (Lin.Map.mem_graph.1 (keep (oy l)
    (x := fun q => Sum.elim (fun _ => x q.2) (y l fun _ => x q.2) q.1) (mem_left.2 fun _ => le_sup_left (a := (y l).graph) (Lin.Map.mem_graph.2 rfl)))) i
  let ρ : K.Map (Option κ × μ) (Option κ) := (Lin.Map.ofMat (.pull (·, ()))).comp (π.right _)
  have le : (row (F · none * w)).image ((products y a).preimage ((M ⊔ Q).pow _)) ≤ Finset.univ.sup fun j => (Bop.val (F j none)).image (Bop.val w - π.comp s).range ⊔
      (row (F j)).image (ρ.image (a j).range) ⊔ Finset.univ.sup fun l => (E.comp (y l) - Bop.val (F j l)).range := image_le_iff.2 fun x m => mem_preimage.2 <| by
    have z : E (∑ j, ∑ l, y l (π fun m => a j (fun _ => x j) (some l, m))) = 0 := by
      refine mem_bot.1 (mem_preimage.1 (kill ?_))
      convert keep (Class.pow _ oM) (x := products y a x) (mem_left.2 fun i => by rw [← pow_sup]; exact mem_pow.2 fun _ => mem_pow.1 (mem_preimage.1 m) _) with i
      rw [show (fun m => products y a x (i, m)) = ∑ j, ∑ l, fun m => y l (fun _ => a j (fun _ => x j) (some l, m)) i by ext; simp [products_apply]]
      simp only [Finset.sum_apply, _root_.map_sum, comm]
    rw [← add_zero (row _ x), ← z, row, Lin.Map.sum_apply, _root_.map_sum, ← Finset.sum_add_distrib]
    refine sum_mem fun j m => Finset.le_sup_of_le (α := K.Sub Unit) m le_rfl (mem_sup.2 ⟨_, mem_sup.2 ⟨_, mem_image.2 ⟨_, mem_image.2 ⟨fun _ => x j, trivial, rfl⟩, rfl⟩, _,
      mem_image.2 ⟨_, mem_image.2 ⟨_, mem_image.2 ⟨fun _ => x j, trivial, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
      ∑ l, (E.comp (y l) - Bop.val (F j l)) (π fun m => a j (fun _ => x j) (some l, m)), sum_mem fun l m => Finset.le_sup_of_le (α := K.Sub Unit) m le_rfl (mem_image.2 ⟨_, trivial, rfl⟩), ?_⟩)
    simp [row, ρ, Fintype.sum_option, first]; abel
  grw [← Lin.Map.rk_image, le, rk_finsetSup_le]
  refine Finset.sum_le_sum fun j _ => (rk_sup_le ..).trans (add_le_add ((rk_sup_le ..).trans (add_le_add ?_ ?_)) (rk_finsetSup_le ..))
  · let g : K.Map (Unit ⊕ Unit) Unit := .ofMat .snd - (π.comp s).comp (.ofMat .fst)
    have e : (Bop.val w - π.comp s).range ≤ g.image (Bop.val w).graph :=
      image_le_iff.2 fun x _ => mem_preimage.2 (mem_image.2 ⟨Sum.elim x (Bop.val w x), Lin.Map.mem_graph.2 rfl, by simp [g]⟩)
    have l : (s.copair (-t)).preimage (Q.pow μ) ≤ g.preimage (t.preimage (Q.pow μ)) := fun x m => mem_preimage.2 <| range <| mem_image.2 ⟨fun i => x (.inr i), trivial, by
      have := ker (mem_preimage.1 m); simp [add_neg_eq_zero] at this; simp [g, this]⟩
    grw [Lin.Map.rk_image, excess_le_rk₂, e, ← excess_bot₂ (g.image _), excess_triangle₄ _ (t.preimage (Q.pow μ)), excess_bot₂, ← HodgeMetricFramesVote.excess_preimage_eq_excess_image₂, ← l, excess_le_dist₂]
  have l : (A j ⊔ Q.pow _).left μ ≤ ρ.preimage (A j) := fun x m => by simpa [ρ] using keep (oA j) m
  grw [Lin.Map.rk_image, excess_triangle₄ _ (A j), ← HodgeMetricFramesVote.excess_preimage_eq_excess_image₂, ← l]

variable {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {Γ : Type} [Group Γ] {T : Y.Toric Γ} {v : V.Var} {φ : Mapped T v} (h : φ.Contains k k₀)

structure IsBasis (R : Ratio k φ) (U : Set Site) (ε : ℝ) : Prop where
  off : Disjoint U R.Q.sites
  fresh : On Uᶜ R.t.graph
  loss : R.loss ≤ ε
  unit (z : Y.Pt → Bop K) : letI e := 6 * ε + Y.gauss.mean fun y => dist (Bop.val (z y)).graph (R.graph y); meanValuationCount Y (-ε) z ≤ e ∧ 1 - meanValuationCount Y ε z ≤ e

include h

theorem exists_isBasis {Q : Frame K G P} {β} {X} (mem : Q ∈ v.frames) (fits : V.Fits Q β) (ne : β ≠ 0) (thin : Q.unit * β.area ≤ ε / 2) (u : U.Countable) (le : Y.sites ⊆ U)
    (d : Disjoint U Q.sites) (share : ∀ X ≤ Q.space, ∀ᶠ y in Y.gauss.mean.ae, Q.unit * β.area * (rk X / rk Q.space - ε / 12) ≤ exc X (Q.K (φ.pt y) β)) (m : k X)
    (big : exc Q.space X ≤ ε * rk Q.space) : ∃ R : Ratio k φ, IsBasis R U ε ∧ R.Q = Q ∧ R.β = β ∧ R.s.range ≤ X.pow _ := by
  have μ₀ := mul_pos Q.unit_pos (Cell.area_pos.2 ne)
  have τ₀ := μ₀.trans_le thin; have ε₀ : 0 < ε := by linarith
  have vol : Q.unit * β.area ≤ rk Q.space := V.exc_K fits v.pt ▸ excess_le_rk₂ ..
  obtain ⟨Λ, int, ge, x, off, bal⟩ := h.exists_balanced (w := Y.gauss.mean) (ε := ε / 3) (h.const (v.const_space mem)) (h.kernel · β mem) (fun _ => V.exc_K fits _) μ₀ Q.countable u d
    Q.on_space (fun _ => Q.on_K ..) τ₀ (by positivity) <| (Cover.Rational.eventually_balanced (r := Q.unit * β.area / rk Q.space) (δ := Q.unit * β.area * (ε / 12))
      ((φ.chow.near β mem).mono φ.ae_le) Q.countable (d.mono_left le) Q.on_space (fun _ => Q.on_K ..) (div_nonneg μ₀.le (rk_nonneg _)) (div_le_one_of_le₀ vol (rk_nonneg _))
        (by positivity) fun X l => le_of_eq_of_le (by simp; ring) (Y.gauss.mean.mono_ae (share X l))).mono fun θ k B l => by linear_combination k B l
  have spanΛ : span Λ = Q.space := by simpa using int.within.span_le.antisymm ge.span_le
  have wΛ : Λ ≲ ball 0 := by within
  have onto : (Y.gauss.mean fun y => gens (twist (ε / 2) Λ) (Λ ⊓ sub X ⊔ sub (Q.K (φ.pt y) β))) ≤ 2 * ε * (Q.unit * β.area) := by
    have a := len_eq_of_le_left (inf_le_left : Λ ⊓ sub X ≤ Λ) (twist (ε / 2) Λ) ⟨_, le_rfl⟩
    have b := FilledFibreForms.length_le_excess (M := Λ) (A := X) τ₀.le le_sup_right le_sup_left
    rw [len_twist_self _ τ₀.le] at a; rw [spanΛ] at a b
    have c : ε / 2 * (1 - ε) ≤ len (Λ ⊓ sub X) (twist (ε / 2) Λ) / rk Q.space := (le_div_iff₀ (μ₀.trans_le vol)).2 (by linear_combination a + b + ε / 2 * big)
    have := (bal (Λ ⊓ sub X) inf_le_left).trans <| Y.gauss.mean.mono (g := fun y => ε / 2 * (Q.unit * β.area) - ε / 2 * gens (twist (ε / 2) Λ) (Λ ⊓ sub X ⊔ sub (Q.K (φ.pt y) β)))
      (fun y => by
        have a := len_eq_of_le_left (inf_le_left : Λ ⊓ sub X ≤ Λ) (twist (ε / 2) Λ ⊔ sub (Q.K (φ.pt y) β)) ⟨_, le_sup_left⟩
        have b := FilledFibreForms.length_le_excess (M := Λ) (A := Q.K (φ.pt y) β) τ₀.le le_sup_left (inf_le_right.trans le_sup_right)
        have c := le_len_sup_twist Λ (Λ ⊓ sub X ⊔ sub (Q.K (φ.pt y) β)) τ₀.le
        rw [sup_right_comm, sup_assoc] at c; rw [spanΛ, V.exc_K fits] at b; linarith) (bdd_len_of_twist (ε / 2) fun _ => le_sup_of_le_left ((twist _).mono inf_le_left))
    rw [Weight.map_sub, PairedFactors.mean_const, Weight.const_mul] at this
    exact le_of_mul_le_mul_left (by linear_combination this + Q.unit * β.area * c) τ₀
  obtain ⟨N, card, full⟩ : ∃ m : ℕ, m * (Q.unit * β.area) ≤ 1 ∧ 1 < (m + 1) * (Q.unit * β.area) :=
    ⟨_, (le_div_iff₀ μ₀).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ μ₀).1 (Nat.lt_floor_add_one _)⟩
  have wX := (inf_le_of_left_le (b := sub X) int).within
  obtain ⟨s, ks, sX, gs⟩ := exists_column (ι := Fin N) h mem fits (by simpa) (x.inf_sub h.1 m).pow (by simpa only [span_lat, Lax.map_pow] using (wX.pow (κ := Fin N)).span_le) τ₀
  obtain ⟨t, kt, ot, tL, gt⟩ : ∃ t : K.Map Unit (Fin N), k t.graph ∧ On Uᶜ t.graph ∧ t.act (ball 0) ≤ Λ.pow _ ∧
      (Y.gauss.mean fun y => gens (Λ.pow _) (t.act (ball 0) ⊔ sub ((Q.K (φ.pt y) β).pow _))) ≤ ε / 2 := by
    obtain ⟨t, kt, tL, gt⟩ := exists_column (ι := Fin N) h mem fits (by simpa) x.pow (by simp [spanΛ]) τ₀
    obtain ⟨S, l, c, oΛ⟩ := ValuedField.Lies.exists_countable off
    obtain ⟨g, f, o⟩ := Cover.Rational.exists_move (c.union Q.countable) u (by sites) (sub t.graph)
    have fix : move g (Λ.pow (Fin N)) = Λ.pow _ := ValuedField.Lies.fixed (Class.pow _ (ValuedField.Lies.inl oΛ)) f
    refine ⟨(perm g).onMap t, by simpa using k.perm_mem g kt, by rwa [move_sub, lies_sub, Hom.map_graph] at o, by rwa [← fix, ← move_ball g, ← move_act, move_le_move_iff],
      le_of_eq_of_le (Weight.congr _ fun y => ?_) gt⟩
    rw [← gens_move g _ (t.act _ ⊔ _), fix, Hom.map_sup, move_act, move_ball, move_sub, On.fixed (Class.pow _ (On.inr (Q.on_K ..))) f]
  have loss : (Y.gauss.mean fun y => rk (t.preimage ((Q.K (φ.pt y) β).pow _))) ≤ ε := by
    refine (Y.gauss.mean.mono (g := fun y => ε / 2 + gens (Λ.pow _) (t.act (ball 0) ⊔ sub ((Q.K (φ.pt y) β).pow _))) fun y => ?_).trans
      (by rw [Weight.map_add, PairedFactors.mean_const]; linarith)
    have e := excess_triangle₄ (Q.space.pow _) (t.range ⊔ (Q.K (φ.pt y) β).pow _) ((Q.K (φ.pt y) β).pow _)
    rw [excess_of_ge₂ le_sup_right, ← exc, excess_pow, V.exc_K fits] at e
    grw [← Cover.Rational.excess_le_generators (Λ.pow (Fin N)), Hom.map_sup, span_sub, span_act, span_ball, Lax.map_pow, spanΛ, t.rk_preimage]; simp at e ⊢; linarith
  refine ⟨⟨Q, β, N, s, t, mem, fits, ne, card, ⟨ks, kt⟩, by rw [lat_pow]; exact ⟨sX.trans_within wX.pow, tL.trans_within int.within.pow⟩⟩, ⟨d, ot, loss, fun z => ?_⟩, rfl, rfl,
    by grw [inf_le_right] at sX; simpa using span.mono sX⟩
  have key (y) := Cover.Rational.gens_ratio (I := ball 0) (A := (Q.K (φ.pt y) β).pow _) (z y) tL sX (by within) (by within) (by within) (by simp) (Class.pow _ off)
    (Class.pow _ (On.mono (Q.on_K ..) d.subset_compl_left)) ot (ε / 2)
  have count (y) := Cover.Rational.count_le_gens 1 (z y) (half_lt_self ε₀)
  have zero A : gens (twist (ε / 2) (Λ ⊓ sub X)) (Λ ⊔ A) = 0 := gens_of_le (le_sup_of_le_left ((twist_le _ τ₀.le).trans inf_le_left))
  simp only [ball_smul, twist_zero, gens_pow, Nat.card_fin, zero, one_mul, Bop.lattice_one, Bop.rank_one, sub_self, add_zero, mul_zero, zero_add] at key count
  have p := Y.gauss.mean.mono fun y => (count y).1.trans (key y).1
  have q := Y.gauss.mean.mono fun y => (count y).2.trans (key y).2
  simp only [Weight.map_add, Weight.map_sub, PairedFactors.mean_const, Weight.const_mul, Ratio.graph, Ratio.kernel, meanValuationCount] at p q ⊢
  grw [onto] at q
  constructor <;> nlinarith

variable (J) in
theorem exists_lifts (Φ : Framed Y V φ.pt) (all : v.frames = V.frames) (p : 0 < ε) : ∃ η > 0, ∀ {κ : Type} [Fintype κ] (o : κ), ∃ c > 0, ∀ {U} {A : J → _} {z : J → κ → _},
    Set.Countable U → Y.sites ⊆ U → (∀ j, φ.Formula k (A j)) → (∀ j y, On U (A j y)) → (∀ j l, z j l ∈ Y.forms (std n fun _ => η)) → (∀ j, 1 - η ≤ Y.gauss.rank (z j o)) →
      (∀ j, (Y.gauss.mean fun y => exc (HodgeMetricFramesVote.ev (.of fun i (_ : Unit) => z j i) y).range (A j y)) < c) → ∃ R : Ratio k φ, IsBasis R U ε ∧
        (∀ i, R.Q.width i ≤ ε) ∧ ∀ j, ∃ a : K.Map Unit (κ × _), a.range ≤ R.Q.space.pow _ ∧ (∀ x, (fun m => a x (o, m)) = R.s x) ∧
          (Y.gauss.mean fun y => exc a.range ((A j y ⊔ (R.Q.K (φ.pt y) R.β).pow κ).left _)) ≤ ε := by
  obtain ⟨δ, δ₀, narrow⟩ := (eventually_all.2 fun i => ((continuous_mul_const (Φ.width 1 i)).tendsto 0).eventually_le_const (u := ε) (by simpa)).exists_gt
  obtain ⟨γ, γ₀, small⟩ := exists_pos_mul_lt p (2 * Fintype.card J)
  have aE : (std n (δ • 1)).Ample := fun _ => by simpa
  have vol := Y.rk_frame_pos aE
  obtain ⟨η, η₀, lt, wide⟩ := ((eventually_lt_nhds δ₀).and ((Continuous.tendsto (f := fun η => rk (Y.frame (std n (δ • 1 - fun _ => η))) * (1 - η)) (by fun_prop) 0).eventually_const_le
    (u := (1 - γ) * rk (Y.frame (std n (δ • 1)))) (by rw [← Pi.zero_def, sub_zero (δ • 1)]; nlinarith))).exists_gt
  refine ⟨η, η₀, fun {κ} _ o => ?_⟩
  obtain ⟨c, c₀, tiny⟩ := exists_pos_mul_lt γ₀ (4 * Fintype.card κ ^ 2)
  refine ⟨_, mul_pos c₀ p, fun {U A z} u le a on mem rank near => ?_⟩
  obtain ⟨β, ⟨Q, m, w, d, H⟩, share, ne, thin⟩ := ((exists_domain (D := std n (δ • 1 - fun _ => η)) Φ (fun _ => by simpa) aE u h all a on (by simpa using mem) near c₀ p o).and
    ((bezout (V := V) (ε := ε / 12) (Φ.width_pos aE) (by positivity)).and (Cell.thin_ne_zero.and
      (Cell.tendsto_area_thin.eventually_le_const (mul_pos (half_pos p) (G.vol_pos (Φ.width_pos aE))))))).exists
  obtain ⟨fits, share⟩ := share Q m w
  choose Θ inside rat close big using H
  have u₀ := Q.unit_pos; have v₀ := rk_nonneg Q.space
  obtain ⟨R, basis, rfl, rfl, range⟩ := exists_isBasis (X := Finset.univ.inf fun j => (Θ j).map (.pull fun _ => o)) h (all ▸ m) fits ne
    (by grw [thin, ← w, mul_left_comm, ← Q.rk_space, rk_le_card]; simp) u le d (fun X l => Φ.generic.eventually (share X l)) (k.finsetInf fun j _ => k.map (rat j)) <| by
    grw [Cover.Rational.excess_finsetInf_le₉, Finset.sum_le_card_nsmul _ _ (2 * γ * rk Q.space) fun j _ => ?_]
    · simp; linear_combination rk Q.space * small.le
    rw [excess_of_ge₂ (map_le_iff.2 fun x m => by simpa using mem_pow.1 (inside j m) o)]
    have := rk_nonneg (Y.frame (std n (δ • 1 - fun _ => η)))
    specialize big j; grw [← rank j, ← wide] at big
    exact le_of_mul_le_mul_left (by linear_combination big + rk Q.space * rk (Y.frame (std n (δ • 1))) * tiny.le) vol
  refine ⟨R, basis, by simpa [w] using narrow, fun j => ?_⟩
  obtain ⟨a, e⟩ := exists_factor (b := .ofMat (.pull (o, ·))) (X := (Θ j).left _) <| range.trans fun x m => by
    choose z m e using fun i => mem_finsetInf.1 (mem_pow.1 m i) j (by simp)
    exact mem_image.2 ⟨fun q => z q.2 q.1, mem_left.2 m, funext fun i => by simpa using congrFun (e i) ()⟩
  refine ⟨a, image_le_iff.2 fun x _ => mem_preimage.2 (mem_pow.2 fun q => mem_pow.1 (inside j (mem_left.1 (e x).1 q.2)) q.1), fun x => by simpa using (e x).2,
    (Y.gauss.mean.mono_ae (g := fun _ => ε) ((close j).mono fun y l => ?_)).trans_eq (by simp)⟩
  grw [show a.range ≤ _ from image_le_iff.2 fun x _ => mem_preimage.2 (e x).1, excess_left₂, l, Nat.card_fin, mul_left_comm, R.card, mul_one]

end SteinbergForms.Canonical.Model.Const
