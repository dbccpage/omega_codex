import Gln.GaussianModel.SteinbergForms.FilledFibre.Irreducible.Gauge
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.AffinoidAtlas

noncomputable section
namespace SteinbergForms.Filling.Irreducible
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Cells MeasureTheory MulOpposite Chow
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (IsProj Deep)
open SteinbergForms.Leaf (Pt Setting IsRow)
open scoped NNReal Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {P : CellParameters G} {S : Shape} {D : Discs S} {Z Z' : Set Site} {μ μ' : ℝ}
  {F : Set (Matrix.SpecialLinearGroup (Fin n) ℚ_[ℓ])} {V Y Ω Ω' : Set (Pt n)}

theorem rank_core_le {x} (c : Cell L P D Z μ x) (c' : Cell L P D Z' μ' x) (fits : Cells.Fits P S Y F) (m : x.2 ∈ Y) (deep : 8 * P.loss < P.err * P.depth)
    (w : ∀ z ∈ P.ball x.2 S.wide, D.weight ((1 - P.err) * D.order P) x.2 z ≤ Leaf.pw (-D.rise)) : c'.core.rank ≤ μ := by
  have := c'.deep_core (((c'.analytic _).smul _).sub ((c.analytic _).smul _)) <| Low.of_le (c.low_sub fits m (t := -(3 * P.loss)) ⟨((c'.analytic _).smul c'.core).near,
    c'.core_le.mono le_top (fun _ => And.left) fun z m => by simp [Discs.weight_eq m.2],
    c'.core_le.mono le_top (fun _ => And.left) fun z m => by grw [w z m, sub_eq_add_neg, Leaf.pw_add]⟩) (smul_set_mono P.leaves.core_subset)
      (fun z m => ⟨antitone_shell _ _ (div_le_div_of_nonneg_right (sub_le_self _ P.loss_pos.le) fits.thick_pos.le) m.1, m.2⟩) le_rfl
  simp only [map_sub, map_smul, op_smul_eq_mul, c'.read_lift, c'.jets_core, mul_sub, c'.proj_core.idem] at this
  rw [← c'.proj_core.count le_rfl]
  exact Bop.Small.count_le ⟨_, this, by grw [Bop.rank_mul_le_right, Bop.rank_mul_le_right, Bop.rank_mul_le_left, ← c.jets_read, Bop.rank_mul_le_left, c.rank_jets]⟩

variable (P D V) in
def ThinPieces (R : ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (O : _) (ρ : Pt n → ι → _) (u : ι → ℝ), Pieces V (Cells.integral V) O ρ ∧ (∀ j, 0 < u j) ∧ ∀ y ∈ V,
  O y ⊆ P.ball y R ∧ S.tube y P.loss D.outer ⊆ O y ∧
    Cells.inner (O y) (ρ y) (fun j => (ℓ : ℝ) ^ (-u j)) ∈ Icc (S.tube y P.depth D.inner) (S.tube y (P.depth - P.loss) D.inner)

theorem pieces_shrink {ι α : Type} {u : α → _} {O} {ρ : Pt n → ι → Pt n → ℝ} (h : Pieces V u O ρ) {c : ι → ℂ_[ℓ]} (l : ∀ i, 1 ≤ ‖c i‖) :
    Pieces V u (fun y => {z ∈ O y | ∀ i, ρ y i z * ‖c i‖ ≤ 1}) fun y i z => ρ y i z * ‖c i‖ := by
  obtain ⟨sat, card, pos, size, ⟨R, r, b⟩, ⟨j, d, p, s⟩, J, _, φ, a, e⟩ := h
  refine ⟨sat, card, fun _ _ _ => mul_nonneg (pos ..) (norm_nonneg _), fun i => (size i).mul_norm (one_pos.trans_le (l i)), ⟨R, r, fun y m z i => b y m z i.1⟩,
    ⟨j, d, p, fun y m z i => s y m z i.1⟩, J, ‹_›, φ, a, fun y m => ⟨?_, fun z i => (e y m).2 z i.1⟩⟩
  rw [(e y m).1]; exact Set.ext fun z => and_congr_left fun h => and_iff_left fun i => (le_mul_of_one_le_right (pos ..) (l i)).trans (h i)

theorem eventually_thinPieces (h : Plain V) (P : CellParameters G) : ∀ᶠ S in thin, ∀ D : Discs S, D.outer = D.inner → ∀ R > D.inner, ∀ U ⊆ V, Leaf.Affinoid U → ThinPieces P D U R := by
  obtain ⟨j, c, p, l⟩ := h.chart
  rw [thin_iff]
  filter_upwards [eventually_cuts h.affinoid.bounded.tame p (j := j) (by simpa using l), shell_small h.affinoid.bounded.tame P.radius_pos] with a ⟨c⟩ small
  obtain ⟨C, inside⟩ := c.eventually_piece.exists
  filter_upwards [eventually_le_div P.loss_pos C] with η ⟨p, u⟩
  filter_upwards [tendsto_wide.eventually (c.mem_shell ((P.depth - P.loss) / η)), eventually_ge_atTop c.M] with M sh big D out R lt U UV aff
  obtain ⟨t, e⟩ := SteinbergRankThree.Bop.exists_rpow D.inner_pos
  have q : 0 < (P.depth - P.loss) / η := div_pos (by linarith [P.loss_le, P.loss_pos]) p
  obtain ⟨w, w₁, w₂⟩ := Leaf.exists_negPower_between (a := ⟨_, D.inner_pos.le⟩) (b := ⟨_, (D.inner_pos.trans (lt_min lt D.inner_lt)).le⟩) (lt_min lt D.inner_lt)
  replace w₁ : D.inner < (ℓ : ℝ) ^ (-w : ℝ) := power_coe w ▸ w₁
  obtain ⟨wR, wM⟩ := lt_min_iff.1 (show (ℓ : ℝ) ^ (-w : ℝ) < min R ((ℓ : ℝ) ^ (-M : ℝ)) from power_coe w ▸ w₂)
  have gt := Leaf.ell_gt
  have base {x : ℝ} (s : ℝ) : x * ℓ ^ M * ‖Leaf.toC (Leaf.scalar (M - w))‖ ≤ (ℓ : ℝ) ^ (-(s - w)) ↔ x ≤ (ℓ : ℝ) ^ (-s) := by
    rw [← coe_nnnorm, Leaf.nnnorm_toC, Leaf.nnnorm_scalar, power_coe, mul_assoc, ← le_div_iff₀ (by positivity), ← Real.rpow_natCast, ← Real.rpow_add (by positivity),
      ← Real.rpow_sub (by positivity)]; push_cast; ring_nf
  have one {x} := @base x w; simp only [sub_self, neg_zero, Real.rpow_zero] at one
  replace base {x} := e ▸ @base x t
  let c' : Cuts U a := ⟨c.ρ, c.M, fun l v m => c.pieces l v (m.mono_right UV), c.le.mono fun _ h z m => h z (UV m),
    fun K => (c.mem_shell K).mono fun _ h z m => h z (UV m), fun l => (c.bdd l).mono fun _ h z m => h z (UV m)⟩
  refine ⟨Option (Eqn n), inferInstance, _, _, (Option.elim · (t - w) fun _ : Eqn n => (P.depth - P.loss) / η),
    pieces_shrink (c'.family aff big) (c := (·.elim (Leaf.toC (Leaf.scalar (M - w))) 1)) (Option.forall.2 ⟨?_, by simp⟩), Option.forall.2 ⟨?_, fun _ => q⟩, fun y m => ?_⟩
  · rw [Option.elim, ← coe_nnnorm, Leaf.nnnorm_toC, Leaf.nnnorm_scalar, power_coe]
    exact Real.one_le_rpow gt.le (by push_cast; linarith [(Real.rpow_lt_rpow_left_iff gt).1 wM])
  · exact sub_pos.2 (neg_lt_neg_iff.1 ((Real.rpow_lt_rpow_left_iff gt).1 (e.trans_lt w₁)))
  replace m := UV m
  have mem {z} (h : z ∈ piece a M y.base (c.ρ y) y) (k : ‖z.base - y.base‖ ≤ D.inner) : z ∈ piece a M y.base (c.ρ y) y ∧
      ∀ i, sizes M y.base (c.ρ y) i z * ‖i.elim (Leaf.toC (Leaf.scalar (M - w))) 1‖ ≤ 1 := ⟨h, Option.forall.2 ⟨one.2 (k.trans w₁.le), fun i => by simpa using h.2 (some i)⟩⟩
  refine ⟨fun z i => ⟨small y m 0 z i.1.1, (one.1 (i.2 none)).trans wR.le⟩,
    fun z i => mem ((inside y m 0 le_rfl z (antitone_shell _ _ (by simpa) i.1)).2 M _ (i.2.trans D.outer_le)) (out ▸ i.2), fun z i => ?_, fun z i =>
      ⟨sh y m z i.1.1.1 ((base.1 (i.2 none)).trans D.inner_lt.le) _ le_rfl fun j => by simpa using! i.2 (some j), base.1 (i.2 none)⟩⟩
  obtain ⟨a, b⟩ := inside y m _ q.le z (antitone_shell _ _ (by rw [sub_div]; linarith) i.1)
  exact ⟨mem (b M _ (i.2.trans D.inner_lt.le)) i.2, Option.forall.2 ⟨base.2 i.2, by simpa using! a⟩⟩

open Local (IsInt) in
open Local.Lengths in
omit [NeZero n] in
theorem subnorm_image {κ ν : σ → Type} [∀ i, Fintype (κ i)] [∀ i, Fintype (ν i)] [HasChart κ] {R : Chart κ} {A : V → ∀ i, Matrix (ν i) (κ i) Cl}
    {M : V → ∀ i, Matrix (κ i) (κ i) Cl} {X : Bop K} {θ : V → ℝ} {b : ℝ} (psh : HasFlatMinorants (analyticOn V) (weak (analyticOn V)) θ)
    (full : Local.Lengths.Full K R) (tight : Chow.Tight (analyticOn V) (weak (analyticOn V)) (0 + 2 * b) A)
    (h : ∀ y, IsInt (M y) ∧ ∀ i, Under i 0 (A y i) (M y i) ∧ Under i 0 (M y i) (A y i)) (d : Deep (-b) X) (l : ∀ y, |θ y| ≤ b) (b0 : 0 ≤ b) :
    HasFlatMinorants (analyticOn V) (weak (analyticOn V)) fun y => (ordOp K R (M y) * X).len (θ y) := by
  classical
  convert subnorm_gauge (J := Unit) (θ := 0 + 2 * b) (T := fun _ y => ordOp K R (M y)) (X := fun _ => X * (Bop.power K b).1) (w := fun _ y => θ y + b) full
    (fun _ => ⟨_, A, ⟨tight.int, tight.mem, fun ε e => tight.slow.imp fun _ => .imp_right fun h => (h ε e).mono fun _ h => ⟨∅, by simp [e], fun p m v s a b u _ => h p m v s a b u⟩⟩,
      fun y => ⟨_, (h y).1, rfl, (h y).2⟩⟩) (fun _ => Bop.deep_zero_iff.1 (d.mul (.power b))) (fun _ => psh.add (.const _)) (fun _ y => by linarith [le_of_abs_le (l y)]) (by linarith) using 2 with y
  have (a : Bop K) (t) : sol (fun _ : Unit => a) (fun _ => t) = a.val.submodulePreimage (ball t) := by ext; simp [sol, Lin.Sub.mem_inter]
  rw [this, ← len_image _ _ _ (Bop.lattice_within_ball ..), ← Bop.lattice, ← Bop.len, ← mul_assoc]
  exact ((Deep.power b).len_mul_right _).antisymm' (by simpa using (Deep.power_inv b).len_mul_right (ordOp K R (M y) * X * (Bop.power K b).1) (θ := θ y) (t := θ y + b))

omit [NeZero n] in
theorem tight_subset {κ ν : σ → Type} [∀ i, Fintype (κ i)] [∀ i, Fintype (ν i)] {A : Y → ∀ i, Matrix (ν i) (κ i) Cl} {θ}
    (h : Chow.Tight (analyticOn Y) (weak (analyticOn Y)) θ A) (l : V ⊆ Y) : Chow.Tight (analyticOn V) (weak (analyticOn V)) θ (A ∘ inclusion l) :=
  let ⟨_, u, k⟩ := h.slow
  have le : ∀ f ∈ analyticOn Y, f ∘ inclusion l ∈ analyticOn V := fun _ ⟨_, a, e⟩ => e ▸ mem_analyticOn (Leaf.Potential.analytic_mono₂ a l)
  have t : Tendsto (Prod.map (inclusion l) (inclusion l)) (weak (analyticOn V)) (weak (analyticOn Y)) :=
    tendsto_iInf.2 fun f => tendsto_iInf.2 fun i => tendsto_comap_iff.2 (tendsto_comap.mono_left (iInf₂_le _ (le f i)))
  ⟨fun _ => h.int _, fun i u v => le _ (h.mem i u v), h.few, _, t u, fun ε e => (k ε e).mono fun _ h _ => h _⟩

set_option maxHeartbeats 600000 in
theorem exists_psh {φ : L.Fun} {R B : ℝ} {θ : V → ℝ} (psh : HasFlatMinorants (analyticOn V) (weak (analyticOn V)) θ) (g : G)
    (fits : Cells.Fits P S Y F) {U} (VU : V ⊆ U) (hV : U ⊆ Y) (pieces : ThinPieces P D U R) (aff : Leaf.Affinoid Ω)
    (sub : ∀ y ∈ U, ∀ z, apart y z ≤ P.radius → z ∈ Ω) (sub' : ∀ y ∈ U, ∀ z ∈ P.ball y R, z ∈ Ω' ∧ D.weight (D.order P) y z ≤ Leaf.pw (-P.loss)) (le : Ω' ⊆ Ω)
    (fix' : ∀ᶠ s : Leaf.Stage in atTop, s.Fixes (· ∈ Ω')) (cZ : Z.Countable) (lZ : L.sites ⊆ Z) (near : φ.Near Ω fun _ => Leaf.pw P.depth) (low : Low φ univ Ω' (-B))
    (tame : ∀ y ∈ U, Tamed P D y (-B) φ) (B0 : 0 ≤ B) (bd : ∀ y, |θ y| ≤ B) (deep : 5 * P.loss + 4 * B + 1 ≤ P.err * P.depth) :
    ∃ ψ, HasFlatMinorants (analyticOn V) (weak (analyticOn V)) ψ ∧ ∀ (y : V) Z' μ (c : Cell L P D Z' μ (g, y)), L.sites ⊆ Z' → Z' ⊆ Z →
      (c.core * c.read φ).len (θ y) ≤ ψ y ∧ ψ y ≤ (c.read φ).len (θ y + 5 * P.loss) := by
  classical
  obtain ⟨ι, _, O, ρ, u, pieces, pos, geom⟩ := pieces
  obtain ⟨s, ⟨gauge, lev⟩, fix, fix'⟩ := (((tendsto_snd.mono_left prod_atTop_atTop_eq.ge).eventually ((exists_measures (σ := σ) (Ω := Ω) pieces aff
    (fun y m z i => sub y m z ((geom y m).1 i).1) pos).and (eventually_ge_atTop L.level))).and (aff.fixes.and fix')).exists
  have loss := P.loss_pos; have dep := P.depth_pos
  have dep' : P.err * P.depth ≤ P.depth := mul_le_of_le_one_left dep.le P.err_mem.2.le
  obtain ⟨Λ, _, ⟨o⟩, f, x, row, dx, app⟩ : ∃ (Λ : Type) (_ : Fintype Λ), Nonempty Λ ∧ ∃ (f : Λ → _) (x : Λ → Bop K),
      (∀ l, IsRow s (f l) ∧ ∀ i u, Leaf.Stage.Analytic s Ω (f l i u) ∧ Val Ω' 0 (f l i u)) ∧ (∀ l, Deep (-B - 1) (x l)) ∧
      Low (φ - ∑ l, op (x l) • L.ofRow s (f l)) univ Ω P.depth := by
    obtain ⟨J, _, f, x, h, e⟩ := exists_low_rows (R := ∅) near le fix' low (by linarith) one_pos (φ.exists_on.choose_spec.2.mono (by simp)) (by simp) (by simp) fix lev
    exact ⟨Option J, inferInstance, inferInstance, (·.elim 0 f), (·.elim 0 x), Option.rec ⟨.zero, fun _ _ => ⟨.const (zero_mem _), fun _ _ => by simp⟩⟩ (h · |>.1),
      Option.rec .zero (h · |>.2.1), by simpa using e⟩
  have : Nonempty Λ := ⟨o⟩
  obtain ⟨_, _, A, tight, gauge⟩ := gauge (f := fun i (p : Λ × _) => f p.1 i p.2)
    (fun i p => ((row p.1).2 i p.2).imp_right fun h y m z k => h z (sub' y m z ((geom y m).1 k)).1)
    (fun i => by rw [Fintype.card_prod, L.card_idx]; exact Nat.le_mul_of_pos_left _ Fintype.card_pos) (P.depth - 5 * P.loss - 2 * B) (0 + 2 * (B + 1))
  choose 𝕜 le M under gauge using gauge
  obtain ⟨W, cW, lW, oS, oX⟩ : ∃ W : Set Site, W.Countable ∧ Z ⊆ W ∧ φ.On W ∧ ∀ l, (x l).On W := by
    obtain ⟨⟨W, c, h⟩, W', c', h'⟩ := And.intro φ.exists_on (Bop.exists_on_family x)
    exact ⟨Z ∪ (W ∪ W'), by simp [*], subset_union_left, h.mono (by sites), fun l => (h' l).mono (by sites)⟩
  obtain ⟨T, C, E, dT, sC, full, hE, mul, ne, blocks⟩ := exists_blocks Λ L cW (lZ.trans lW)
  have : HasChart fun i => Λ × L.Idx i := ⟨by simpa [L.card_idx] using (Scale.Poly.const (Fintype.card Λ)).mul (Scale.Poly.N.pow (2 * n - 1)),
    .of_forall fun i => Fintype.card_pos_iff.1 (by simp [L.card_idx, Fintype.card_pos, pow_pos (σ.N_pos i)])⟩
  let k := L.cut s.2 (g • P.leaves.supp)
  have dk : Deep 0 k := Bop.deep_zero_iff.2 Setting.norm_cut
  let X := ∑ l, E l o * (k * x l)
  have dX : Deep (-(B + 1)) X := .sum fun l _ => (hE ..).1.mul (dk.mul (dx l) le_rfl)
  have pE : IsProj (E o o) := ⟨(hE ..).1, by simp [mul]⟩
  have com {z : Bop K} (h : z.On W) (k l) : Commute z (E k l) := h.commute (hE k l).2 dT
  have r1 : 0 < (E o o).rank := (Bop.rank_nonneg _).lt_of_ne' (mt Bop.rank_eq_zero.1 (ne o))
  refine ⟨_, (subnorm_image psh full (tight_subset tight VU) (fun y => ⟨⟨_, (gauge (inclusion VU y)).mem⟩, under _⟩) dX (fun y => by linarith [bd y])
    (by linarith)).const_mul (inv_pos.2 r1).le, fun y => ?_⟩
  obtain ⟨b₁, b₂⟩ := abs_le.1 (bd y)
  rw [← coe_inclusion VU y]; generalize inclusion VU y = y, θ y = θ at b₁ b₂ ⊢
  intro Z' μ c sZ lZ
  replace lW := lZ.trans lW
  have ball (r) : P.ball y.1 r ⊆ Ω := fun z m => sub y y.2 z m.1
  have row' (l) := (row l).imp (·.mono (t := (𝕜 y, s.2)) ⟨le y, le_rfl⟩) fun h i u => (h i u).1.mono (t := (𝕜 y, s.2)) ⟨le y, le_rfl⟩
  have eq := Setting.ofRow_eq (L := L) (s := (𝕜 y, s.2)) (t := s) rfl
  obtain ⟨m, hm, factor⟩ := (gauge y).exists_factor c row' (ball _) fits (hV y.2) (fix.mono ⟨le y, le_rfl⟩) (geom y y.2).2.1 (geom y y.2).2.2.1
  choose w ow dw rel using (gauge y).exists_cofactor (t := -B) (y := x) c row' fits (hV y.2) (fix.mono ⟨le y, le_rfl⟩) lev (geom y y.2).2.2.2
    (c.lift_le.mono le_top (fun z m => ((geom y y.2).1 m).1) fun z m => by grw [(sub' y y.2 z ((geom y y.2).1 m)).2, ← Leaf.pw_add]; exact Leaf.negPower_anti (by linarith)) (by
      have := D.rise_nonneg; have t := tame y y.2
      rw [eq, ← sub_sub_cancel φ (∑ l, _)]
      exact ⟨t.1.sub (Setting.Fun.IsBoundedByPow.near (app.of_le le_rfl (ball _))), t.2.sub (app.of_le le_rfl (ball _)), t.3.sub (app.of_le le_rfl (ball _))⟩) sZ
  simp only [eq] at factor rel
  replace app := c.deep_of_ball fits (hV y.2) (app.of_le (subset_univ _) (ball _) le_rfl); replace blocks := blocks (M y) ⟨_, (gauge y).mem⟩ o
  have or := c.on_read lW oS
  rw [map_sub] at app; generalize ordOp K C (M y) = Q at blocks
  rw [le_inv_mul_iff₀ r1, inv_mul_le_iff₀ r1, ← pE.len_mul (hE o o).2 ((c.on_core.mono lW).mul or) dT.symm, ← pE.len_mul (hE o o).2 or dT.symm]
  have key {a b u : Bop K} {t θ'} (d : Deep t u) (h : Deep θ (a - u * b)) (l : θ ≤ θ' + t) : a.len θ ≤ b.len θ' := by
    grw [Bop.len_le_add θ a (u * b), h.len, d.len_mul_left b l, add_zero]
  refine ⟨key (u := ∑ l, c.core * m l * E o l) (t := 0) (.sum fun l _ => (c.proj_core.deep.mul (hm l).1 le_rfl).mul (hE ..).1) ?_ (by simp),
    key (u := ∑ l, E l o * w l) (t := -(5 * P.loss)) (.sum fun l _ => (hE ..).1.mul (dw l)) ?_ (by simp)⟩
  · have eq : (∑ l, c.core * m l * E o l) * (Q * X) = E o o * ∑ l, c.core * (∑ j, m j * block L (M y) j l) * (k * x l) := by
      simp only [X, blocks, Finset.sum_mul_sum, mul_assoc (_ * m _), ← mul_assoc (E _ _) (E _ _), mul, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, (com ((c.on_core.mul (hm _).2).mono lW) o o).left_comm]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    refine (pE.deep.mul (t := θ) ((c.proj_core.deep.mul app).add (.sum (F := .univ) fun l _ => (factor l).mul (dk.mul (dx l) le_rfl)))).of_eq ?_
    rw [eq]
    simp only [map_sum, map_smul, op_smul_eq_mul, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc c.core (c.read _), ← mul_assoc (c.read _), k, read_mul_cut c,
      ← Finset.mul_sum, mul_add]; abel
  refine (Deep.sum (F := .univ) fun l _ => (hE l o).1.mul (t := θ) ((rel l).mono.sub ((dw l).mul app))).of_eq ?_
  simp only [X, blocks, Finset.sum_mul, (com ((ow _).mono lW) o o).mul_mul_mul_comm, mul, ↓reduceIte, mul_sub (w _), sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, ← mul_sub (E _ _)]
  rfl

end SteinbergForms.Filling.Irreducible
