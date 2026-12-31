import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.GaugeReading
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.GaugePlurisubharmonicity

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Cells MeasureTheory MulOpposite
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (IsProj Deep)
open SteinbergForms.Leaf (Pt Setting IsRow pw)
open scoped NNReal Pointwise Kronecker
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} {Γ G Λ : Type} {t δ η θ Θ B : ℝ} {R : Set Site} {e m a b a' b' : Bop K} {N : K.Mod Unit}

def pair (e : Bop K) (N : K.Mod Unit) (θ t : ℝ) (a b : Bop K) : ℝ := cost N θ (((1 - e) * a).lattice ⊔ twist t b.lattice)

theorem pair_le (big : ball 0 ≤ N) (lies : Lies R N) (p : IsProj e) (o : e.On R) (om : m.On Rᶜ) (d : Deep (-δ) m) (d0 : 0 ≤ δ) (l : θ ≤ Θ) (l' : θ - t ≤ Θ) (a b a' b') :
    pair e N θ t a' b' ≤ pair e N θ t a b + δ * (a.rank + b.rank) + ((a' - m * a).len Θ + (b' - m * b).len Θ) := by
  have w (x : Bop K) := x.lattice_within
  have c := ((Bop.On.one.sub o).commute om disjoint_compl_right).left_comm a
  have le : ((1 - e) * a').lattice ⊔ twist t b'.lattice ≤
      m.val.act (((1 - e) * a).lattice ⊔ twist t b.lattice) ⊔ (((1 - e) * (a' - m * a)).lattice ⊔ twist t (b' - m * b).lattice) := by
    rw [act_sup, act_twist, ← Bop.lattice_mul, ← Bop.lattice_mul, sup_sup_sup_comm, ← Hom.map_sup, ← c]
    grw [← Bop.lattice_add_le, ← Bop.lattice_add_le, ← mul_add, add_sub_cancel, add_sub_cancel]
  have rank : rk (span (((1 - e) * a).lattice ⊔ twist t b.lattice)) ≤ a.rank + b.rank := by
    simp only [Hom.map_sup, span_twist, Bop.span_lattice]; exact (rk_sup_le ..).trans (add_le_add (Bop.rank_mul_le_right ..) le_rfl)
  have bd : ((1 - e) * a).lattice ⊔ twist t b.lattice ≲ ball 0 := by within
  rw [pair, pair]; generalize ((1 - e) * a).lattice ⊔ twist t b.lattice = Λ at *
  have := m.act_within bd
  refine (len_mono_left le _).trans ((len_sup_le ..).trans (add_le_add ?_ ((len_sup_le ..).trans (add_le_add ?_ ?_))))
  · grw [← rank, ← cost_colength_add_le big bd d0, len_image _ _ _]
    refine len_mono_right _ (act_le_iff.1 ?_)
    have := (twist θ).mono (((Bop.on_power Rᶜ δ).mul om).act_le (by simpa using lies) (Bop.deep_zero_iff.1 ((Deep.power δ).mul d)))
    simpa using this
  · exact (len_mono_right _ ((twist θ).mono big)).trans (by rw [twist_ball]; exact p.compl.deep.len_mul_left (a' - m * a))
  · rw [len_twist_left _ _ _, twist_twist]
    exact len_mono_right (Z := ball Θ) _ (le_trans (by rw [twist_ball]; gcongr; linarith) ((twist _).mono big))

theorem pair_proj (big : ball 0 ≤ N) (lies : Lies R N) (o : e.On R) (p : IsProj m) (om : m.On Rᶜ) (oa : a.On R) (ob : b.On R) :
    pair e N θ t (m * a) (m * b) = m.rank * pair e N θ t a b := by
  have w (x : Bop K) := x.lattice_within
  rw [pair, pair, ← cost_latticeLength_proj p om (by sites) (by sites), act_sup, act_twist, ← Bop.lattice_mul, ← Bop.lattice_mul,
    ((Bop.On.one.sub o).commute om disjoint_compl_right).left_comm]

variable [AdicField σ K] [Group Γ] [Group G] [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G}

variable (L Λ) in
theorem exists_blocks [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (c : R.Countable) (l : L.sites ⊆ R) :
    ∃ (T : Set Site) (C : Chart fun i => Λ × L.Idx i) (E : Λ → Λ → Bop K), Disjoint R T ∧ ↑C.sites ⊆ T ∪ L.sites ∧ Local.Lengths.Full K C ∧
      (∀ k l, Deep 0 (E k l) ∧ (E k l).On T) ∧ (∀ k l k' l', E k l * E k' l' = if l = k' then E k l' else 0) ∧ (∀ o, E o o ≠ 0) ∧
      ∀ M, Local.IsInt M → ∀ o (z : Λ → Bop K), ordOp K C M * ∑ l, E l o * z l = ∑ k, E k o * ∑ l, block L M k l * z l := by
  obtain ⟨Q, d, one⟩ := exists_chart_one K (ι := fun _ : σ => Λ) (.const _) (.of_forall fun _ => inferInstance) c
  have dd : Disjoint Q.sites L.chart.sites := Finset.disjoint_coe.1 (d.mono_left (subset_union_right.trans l)).symm
  have int (k l : Λ) : Local.IsInt fun _ : σ => Matrix.single k l (1 : Cl) := ⟨⊥, fun _ _ _ => by simp only [Matrix.single_apply]; split; exacts [one_mem _, zero_mem _]⟩
  have ord (k l) := Local.Lengths.ordinary (int k l)
  have mul (k l k' l') : (ordOp K Q fun _ => .single k l 1) * (ordOp K Q fun _ => .single k' l' 1) = if l = k' then ordOp K Q fun _ => .single k l' 1 else 0 := by
    rw [← ordOp_mul Q (ord ..) (ord ..)]; split <;> simp [*]
  refine ⟨_, Q.tens L.chart dd, _, d, by rw [Chart.tens_sites, Finset.coe_union]; exact union_subset_union_right _ subset_union_right, ⟨fun {_} => ?_, fun _ => Class.bot _⟩,
    fun k l => ⟨Bop.deep_zero_iff.2 (Local.Lengths.norm_op (int k l)), on_ordOp ..⟩, mul, fun o z => ?_, fun M h o z => ?_⟩
  · convert (ordOp_one_kronecker one dd (Local.Lengths.ordinary Local.Lengths.isInt_one)).trans L.chart_one; rw [Matrix.one_kronecker_one]; congr!
  · have this (k : Λ) : (ordOp K Q fun _ => .single k k 1) = 0 := by
      simpa only [mul, ↓reduceIte, mul_zero, zero_mul] using congr((ordOp K Q fun _ => .single k o 1) * $z * ordOp K Q fun _ => .single o k 1)
    simpa [this, Matrix.sum_single_one, ordOp_eq_one.2 one] using ordOp_sum (K := K) (s := .univ) Q fun k _ => ord k k
  have b (k l) := Local.Lengths.ordinary (Local.Lengths.isInt_submatrix h (fun _ => (k, ·)) fun _ => (l, ·))
  have : M = fun i => ∑ p : Λ × Λ, Matrix.single p.1 p.2 (1 : Cl) ⊗ₖ (M i).submatrix (p.1, ·) (p.2, ·) := by
    ext i u v; simp [Matrix.sum_apply, Matrix.single_apply, Fintype.sum_prod_type, ite_and]
  conv_lhs => rw [this, ordOp_sum (Q.tens L.chart dd) fun (p : Λ × Λ) _ => (ord p.1 p.2).kronecker (b p.1 p.2)]
  simp only [ordOp_kronecker _ _ dd (ord ..) (b ..), Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, (commute_ordOp (K := K) _ _ dd.symm _ _).mul_mul_mul_comm, mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl

variable [NeZero n] {P : CellParameters G} {S : Shape} {D : Discs S} {Z : Set Site} {μ : ℝ} {F : Set (Matrix.SpecialLinearGroup (Fin n) ℚ_[ℓ])} {V Y Ω : Set (Pt n)}

variable (P D V) in
def HasPieces : Prop := ∃ (ι : Type) (_ : Fintype ι) (O : _) (ρ : Pt n → ι → _) (u : ι → ℝ), Pieces V (Cells.integral V) O ρ ∧ (∀ j, 0 < u j) ∧ ∀ y ∈ V,
  (∀ z ∈ O y, apart y z ≤ P.radius) ∧ S.tube y P.loss D.outer ⊆ O y ∧
    Cells.inner (O y) (ρ y) (fun j => (ℓ : ℝ) ^ (-u j)) ∈ Icc (S.tube y P.depth D.inner) (S.tube y (P.depth - P.loss) D.inner)

set_option maxHeartbeats 1000000 in
theorem exists_subnorm {g : G} {φ : Fin 2 → L.Fun} (c : ∀ y : V, Cell L P D Z μ (g, y)) (fits : Cells.Fits P S Y F) (hV : V ⊆ Y) (pieces : HasPieces P D V)
    (aff : Leaf.Affinoid Ω) (sub : ∀ y ∈ V, ∀ z, apart y z ≤ P.radius → z ∈ Ω) (cR : R.Countable) (cZ : Z.Countable) (dZ : Disjoint R Z) (lZ : L.sites ⊆ Z)
    (near : ∀ a, (φ a).Near Ω fun _ => pw P.depth) (low : ∀ a, Low (φ a) univ Ω (-![δ, B] a)) (oT : (φ 0).On Z)
    (inv : ∀ y, ∃ v : Bop K, v.On Z ∧ Deep (-δ) v ∧ ∀ a, ((c y).read (φ a) - (c y).read (φ 0) * (v * (c y).read (φ a))).rank ≤ η)
    (core : 2 * n * P.err * μ ≤ η)
    (d0 : 0 < δ) (dB : δ ≤ B) (t0 : 0 ≤ θ) (tB : θ + B ≤ Θ) (deep : 5 * P.loss + 8 * Θ ≤ P.err * P.depth) (pe : IsProj e) (oe : e.On R)
    {w : V → ℝ} (hw : HasFlatMinorants (analyticOn V) (weak (analyticOn V)) w) {b : ℝ} (bd : ∀ y, w y ∈ Icc (-B) b) (lb : 2 * B ≤ b)
    {N : V → K.Mod Unit} (an : IsAnalytic R (θ + 2 * b) N) (hN : ∀ y, ball 0 ≤ N y ∧ Lies R (N y)) : ∃ ψ, HasFlatMinorants (analyticOn V) (weak (analyticOn V)) ψ ∧
      ∀ y, |pair e (N y) θ (w y) ((c y).read (φ 0)) ((c y).read (φ 1)) + w y - ψ y| ≤ 6 * δ * μ + 10 * Θ * η := by
  classical
  obtain ⟨ι, _, O, ρ, u, pieces, pos, geom⟩ := pieces
  obtain ⟨s, ⟨gauge, lev⟩, fix⟩ := (((tendsto_snd.mono_left prod_atTop_atTop_eq.ge).eventually ((exists_gauge (σ := σ) (Ω := Ω) pieces aff
    (fun y m z i => sub y m z ((geom y m).1 z i)) pos).and (eventually_ge_atTop L.level))).and aff.fixes).exists
  have hB (a) : ![δ, B] a ∈ Icc 0 B := by fin_cases a <;> constructor <;> simp <;> linarith
  have err := P.err_mem; have loss := P.loss_pos; have dep := P.depth_pos
  have dep' : P.err * P.depth ≤ P.depth := mul_le_of_le_one_left dep.le err.2.le
  obtain ⟨Λ, _, ⟨o⟩, f, x, row, dx, ox, app⟩ : ∃ (Λ : Type) (_ : Fintype Λ), Nonempty Λ ∧ ∃ (f : Λ → _) (x : Fin 2 → Λ → Bop K),
      (∀ l, IsRow s (f l) ∧ ∀ i u, Leaf.Stage.Analytic s Ω (f l i u) ∧ Val Ω 0 (f l i u)) ∧ (∀ a l, Deep (-![δ, B] a - δ) (x a l)) ∧ (∀ l, (x 0 l).On Rᶜ) ∧
      ∀ a, Low (φ a - ∑ l, op (x a l) • L.ofRow s (f l)) univ Ω P.depth := by
    obtain ⟨J, _, f, x, h, e⟩ := exists_rows (near 0) (low 0) (by linarith [(hB 0).1]) d0 (oT.mono (dZ.subset_compl_left.trans subset_union_left)) cR (dZ.mono_right lZ) fix lev
    obtain ⟨J', _, f', x', h', e'⟩ := exists_rows (R := ∅) (near 1) (low 1) (by linarith [(hB 1).1]) d0 ((φ 1).exists_on.choose_spec.2.mono (by simp)) (by simp) (by simp) fix lev
    refine ⟨Option (J ⊕ J'), inferInstance, inferInstance, (·.elim 0 (Sum.elim f f')), ![(·.elim 0 (Sum.elim x 0)), (·.elim 0 (Sum.elim 0 x'))], ?_,
      Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_, Fin.forall_fin_two.2 ⟨by simpa using e, by simpa using e'⟩⟩ <;> rintro (_ | j | j)
    exacts [⟨.zero, fun _ _ => ⟨.const (zero_mem _), fun _ _ => by simp⟩⟩, (h j).1, (h' j).1, .zero, (h j).2.1, .zero, .zero, .zero, (h' j).2.1, .zero, (h j).2.2, .zero]
  have : Nonempty Λ := ⟨o⟩
  obtain ⟨_, _, A, tight, gauge⟩ := gauge (f := fun i (p : Λ × _) => f p.1 i p.2) (fun i p => (row p.1).2 i p.2)
    (fun i => by rw [Fintype.card_prod, L.card_idx]; exact Nat.le_mul_of_pos_left _ Fintype.card_pos) (P.depth - 5 * P.loss - 5 * Θ) (θ + 2 * b)
  choose 𝕜 le M under gauge using gauge
  obtain ⟨W, cW, lW, oS, oX⟩ : ∃ W : Set Site, W.Countable ∧ R ∪ Z ⊆ W ∧ (∀ a, (φ a).On W) ∧ ∀ a l, (x a l).On W := by
    obtain ⟨⟨W, c, h⟩, W', c', h'⟩ := And.intro (φ 1).exists_on (Bop.exists_on_family (Function.uncurry x))
    exact ⟨R ∪ Z ∪ (W ∪ W'), by simp [*], subset_union_left, Fin.forall_fin_two.2 ⟨oT.mono (by sites), h.mono (by sites)⟩, fun a l => (h' (a, l)).mono (by sites)⟩
  rw [union_subset_iff] at lW
  obtain ⟨T, C, E, dT, sC, full, hE, mul, ne, blocks⟩ := exists_blocks Λ L cW (lZ.trans lW.2)
  have : HasChart fun i => Λ × L.Idx i := ⟨by simpa [L.card_idx] using (Scale.Poly.const (Fintype.card Λ)).mul (Scale.Poly.N.pow (2 * n - 1)),
    .of_forall fun i => Fintype.card_pos_iff.1 (by simp [L.card_idx, Fintype.card_pos, pow_pos (σ.N_pos i)])⟩
  let k := L.cut s.2 (g • P.leaves.supp)
  have dk : Deep 0 k := Bop.deep_zero_iff.2 Setting.norm_cut
  have ok : k.On Z := Setting.on_cut.mono (subset_union_left.trans lZ)
  let X (a) := ∑ l, E l o * (k * x a l)
  have dX (a) : Deep (-![δ, B] a - δ) (X a) := .sum fun l _ => (hE ..).1.mul (dk.mul (dx a l) le_rfl)
  have pE : IsProj (E o o) := ⟨(hE ..).1, by simp [mul]⟩
  have com {z : Bop K} (h : z.On W) (k l) : Commute z (E k l) := h.commute (hE k l).2 dT
  have XE (a) : X a * E o o = X a := by
    simp only [X, Finset.sum_mul, mul_assoc (E _ _), (com ((ok.mono lW.2).mul (oX ..)) o o).eq]; simp only [← mul_assoc, mul, ↓reduceIte]
  have r1 : 0 < (E o o).rank := (Bop.rank_nonneg _).lt_of_ne' (mt Bop.rank_eq_zero.1 (ne o))
  refine ⟨_, (cost_subnorm_latticeLength (X := (1 - e) * X 0) (Y := X 1) an cR full (by sites) tight (fun y => ⟨⟨_, (gauge y).mem⟩, under y⟩)
    (pe.compl.deep.mul (dX 0) (by simp; linarith)) ((dX 1).mono (by simp; linarith)) pE (XE 1) hw
    (fun y => abs_le.2 ⟨by linarith [(bd y).1], (bd y).2⟩) (by linarith) t0 le_rfl).affine (inv_pos.2 r1) 0, fun y => ?_⟩
  obtain ⟨v, ov, dv, inv⟩ := inv y
  have ball : P.ball y.1 S.wide ⊆ Ω := fun z m => sub y y.2 z m.1
  have row' (l) := (row l).imp (·.mono (t := (𝕜 y, s.2)) ⟨le y, le_rfl⟩) fun h i u => (h i u).imp_left (·.mono (t := (𝕜 y, s.2)) ⟨le y, le_rfl⟩)
  obtain ⟨m, hm, factor⟩ := (gauge y).exists_factor (c y) row' ball fits (hV y.2) (fix.mono ⟨le y, le_rfl⟩) (geom y y.2).2.1 (geom y y.2).2.2.1
  have rel {t z} := (gauge y).relation (t := t) (y := z) (c y) row' ball fits (hV y.2) lev (geom y y.2).2.2.2
  simp only [Setting.ofRow_eq (s := (𝕜 y, s.2)) (t := s) rfl] at factor rel
  have read {ψ t} (h : Low ψ univ Ω t) := (c y).deep_of_ball fits (hV y.2) (h.of_le (subset_univ _) ((P.ball_mono _ D.outer_le).trans ball) le_rfl)
  replace app (a) := read (app a); replace low (a) := read (low a); replace blocks := blocks (M y) ⟨_, (gauge y).mem⟩ o
  simp only [map_sub, map_sum, map_smul, op_smul_eq_mul] at app
  have or (a) := (c y).on_read lW.2 (oS a)
  have rr (a) : ((c y).read (φ a)).rank ≤ μ := by grw [← (c y).jets_read, Bop.rank_mul_le_left, (c y).rank_jets]
  have dG : Deep 0 (ordOp K C (M y)) := Bop.deep_zero_iff.2 (Local.Lengths.norm_op ⟨_, (gauge y).mem⟩)
  have oG : (ordOp K C (M y)).On Rᶜ := (on_ordOp ..).mono (by sites)
  have oE (k l) : (E k l).On Rᶜ := (hE k l).2.mono (by sites)
  have r0 := (E o o).rank_nonneg
  generalize ordOp K C (M y) = Q at dG oG blocks
  have one (a) : (E o o * (c y).read (φ a) - (∑ l, (c y).core * m l * E o l) * (Q * X a)).len Θ ≤ 5 * Θ * ((E o o).rank * η) := by
    obtain ⟨b₁, b₂⟩ := hB a
    have eq : (∑ l, (c y).core * m l * E o l) * (Q * X a) = E o o * ∑ l, (c y).core * (∑ j, m j * block L (M y) j l) * (k * x a l) := by
      simp only [X, blocks, Finset.sum_mul_sum, mul_assoc (_ * m _), ← mul_assoc (E _ _) (E _ _), mul, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, (com (((c y).on_core.mul (hm _).2).mono lW.2) o o).left_comm]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    refine (Bop.Small.len_le (ε := (E o o).rank * η) (s := -(4 * Θ)) ⟨E o o * ((c y).jets - (c y).core) * (c y).read (φ a), ?_, ?_⟩ (.sub (pE.deep.mul (low a))
      ((Deep.sum (t := 0) fun l _ => ((c y).proj_core.deep.mul (hm l).1 le_rfl).mul (hE ..).1).mul (dG.mul (dX a) le_rfl)))).trans_eq (by ring)
    · refine (pE.deep.mul (t := Θ) (((c y).proj_core.deep.mul (app a)).add (.sum (F := .univ) fun l _ => (factor l).mul (dk.mul (dx a l) le_rfl)))).of_eq ?_
      rw [eq, mul_assoc (E o o), sub_mul, (c y).jets_read]
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc (c y).core ((c y).read _), ← mul_assoc ((c y).read _), k, read_mul_cut (c y), ← Finset.mul_sum, mul_add]; abel
    grw [Bop.rank_mul_le_left, (hE o o).2.rank_mul (((c y).on_jets.sub (c y).on_core).mono lW.2) dT.symm, ← core, (c y).rank_margin]
  have two (a) : (Q * X a - Q * X 0 * v * (E o o * (c y).read (φ a))).len Θ ≤ 5 * Θ * ((E o o).rank * η) := by
    obtain ⟨b₁, b₂⟩ := hB a
    obtain ⟨p, proj, rank, eq⟩ := Bop.exists_right_proj (E o o * ((c y).read (φ a) - (c y).read (φ 0) * (v * (c y).read (φ a))))
    have du := dv.mul (low a) le_rfl; have dp : Deep 0 (E o o * (1 - p)) := pE.deep.mul proj.compl.deep
    have dd : Deep (-(4 * Θ)) (Q * (X a - X 0 * (v * (c y).read (φ a)))) := dG.mul (t := -(4 * Θ)) (.sub (dX a).mono ((dX 0).mul du (by simp; linarith)))
    rw [mul_assoc, (com (ov.mono lW.2) ..).left_comm, mul_assoc, ← mul_assoc (X 0), XE, ← mul_sub]
    refine (Bop.Small.len_le (ε := (E o o).rank * η) ⟨Q * (X a - X 0 * (v * (c y).read (φ a))) * p, ?_, ?_⟩ dd).trans_eq (by ring)
    swap; · grw [Bop.rank_mul_le_right, rank, (hE o o).2.rank_mul ((or a).sub ((or 0).mul ((ov.mono lW.2).mul (or a)))) dT.symm, inv]
    have z : ((c y).read (φ a) - (c y).read (φ 0) * (v * (c y).read (φ a))) * (E o o * (1 - p)) = 0 := by
      rw [← mul_assoc _ (E o o), (com ((or a).sub ((or 0).mul ((ov.mono lW.2).mul (or a)))) ..).eq, mul_sub _ 1, eq, mul_one, sub_self]
    have := @rel (-![δ, B] a - 3 * δ) (fun l => (x a l - x 0 l * (v * (c y).read (φ a))) * (E o o * (1 - p)))
      (fun l => Deep.mul (s := -![δ, B] a - 3 * δ) (.sub (dx a l).mono ((dx 0 l).mul du (by simp; linarith))) dp)
      ((Deep.mul (s := -![δ, B] a - 3 * δ + P.depth) (.sub ((app 0).mul du) (app a).mono) dp).of_eq (by
        rw [← add_zero (_ * (E o o * _)), ← z, ← add_mul]
        simp only [← mul_assoc _ _ (E o o * _), ← Finset.sum_mul]; congr 1
        simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]; abel))
    refine (Deep.sum (F := .univ) fun l _ => (hE l o).1.mul (this l)).of_eq ?_
    rw [← blocks, ← mul_one_sub, mul_assoc Q]
    conv_rhs => rw [← XE a, ← XE 0, mul_assoc (X 0), ← (com ((ov.mono lW.2).mul (or a)) ..).eq, ← mul_assoc (X 0), ← sub_mul, mul_assoc]
    simp only [X, k, sub_mul, Finset.sum_mul, mul_sub (E _ _) (_ * _), mul_sub (L.cut ..), Finset.sum_sub_distrib, mul_assoc]
  have x₁ := pair_le (Θ := Θ) (θ := θ) (t := w y) (δ := 0) (m := ∑ l, (c y).core * m l * E o l) (hN y).1 (hN y).2 pe oe
    (.sum fun l _ => (((c y).on_core.mul (hm l).2).mono dZ.subset_compl_left).mul (oE ..)) (.sum fun l _ => ((c y).proj_core.deep.mul (hm l).1 le_rfl).mul (hE ..).1)
    le_rfl (by linarith) (by linarith [(bd y).1]) (Q * X 0) (Q * X 1) (E o o * (c y).read (φ 0)) (E o o * (c y).read (φ 1))
  have x₂ := pair_le (Θ := Θ) (θ := θ) (t := w y) (δ := 3 * δ) (m := Q * X 0 * v) (hN y).1 (hN y).2 pe oe
    ((oG.mul (.sum fun l _ => (oE ..).mul ((ok.mono dZ.subset_compl_left).mul (ox l)))).mul (ov.mono dZ.subset_compl_left))
    ((dG.mul (dX 0) le_rfl).mul dv (by simp; linarith)) (by linarith) (by linarith) (by linarith [(bd y).1])
    (E o o * (c y).read (φ 0)) (E o o * (c y).read (φ 1)) (Q * X 0) (Q * X 1)
  rw [pair_proj (hN y).1 (Lies.mono (hN y).2 lW.1) (oe.mono lW.1) pE ((hE ..).2.mono dT.subset_compl_left) (or 0) (or 1)] at x₁ x₂
  grw [(hE o o).2.rank_mul (or 0) dT.symm, (hE o o).2.rank_mul (or 1) dT.symm, rr, rr] at x₂
  rw [← ((Bop.On.one.sub oe).commute oG disjoint_compl_right).left_comm, ← pair]
  have : 0 ≤ δ * ((E o o).rank * μ) := by have := (Bop.rank_nonneg _).trans (rr 0); positivity
  rw [abs_le]; constructor <;> refine le_of_mul_le_mul_left ?_ r1 <;> rw [add_zero, mul_sub, mul_inv_cancel_left₀ r1.ne'] <;> linarith [one 0, one 1, two 0, two 1]

end SteinbergForms.Filling.Chow
