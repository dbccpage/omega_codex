import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.TaylorSeries
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.Cauchy
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.Model

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree.Half SteinbergRankThree.Half.Coef Submodule Pair Filter Topology MvPowerSeries Pencil.Family
open SteinbergRankThree (Entries)
open Maass (Scale)
open Fintype (card)
open scoped Pointwise NNReal

variable [SteinbergRankThree.Datum] {𝕜 𝕜' : Coef} {ι P 𝒜 α : Type} [Fintype ι] [Leaf P] [Fintype α] [CommRing 𝒜] [Algebra 𝕜.int 𝒜] {σ : Scale} {θ u η : ℝ} {Y Y' : Set P} {R : ℕ}
  {L : Pencil 𝕜 ι (Var P)} {ζ : Var P → 𝒜} {Θ : σ → Set (α → MvPowerSeries ι Cl)} {o : Orders ι α}

theorem span_sup_congr {I V : Type} [AddCommGroup V] [Module 𝕜.int V] {Z : Submodule 𝕜.int V} {f g : I → V} (h : ∀ i, f i - g i ∈ Z) :
    span 𝕜.int (.range f) ⊔ Z = span 𝕜.int (.range g) ⊔ Z := by
  simp only [sup_comm _ Z, ← comap_map_mkQ, map_span, ← Set.range_comp]; congr! 3
  exact funext fun i => (Submodule.Quotient.eq _).2 (h i)

theorem Configuration₂.Hom.near_ker {β : Type} {c c' : Configuration₂ 𝕜 β} {f Z B e} (h : c.Hom c' f) (v : c'.Valid) (o : c'.top ≤ c.top.map f ⊔ c'.bot) (l : c'.bot ≤ Z) (z : Z ≤ c'.top)
    (t : Thin Z c'.bot e) (b : B = c.top ⊓ Z.comap f ⊔ c.bot) : Configuration₂.Near ⟨c.V, c.top, B, c.sub, c.unit⟩ c' e := by
  subst b; rw [← zero_add e]
  refine .trans (c' := { c' with bot := Z }) (Configuration₂.Hom.near_of_onto (f := f) ⟨h.sub_le, z, h.top, ?_, fun b => ?_⟩ (o.trans (sup_le_sup_left l _)) (thin_of_le le_sup_left le_rfl))
    (Configuration₂.Hom.near_of_onto (c := c') (c' := { c' with bot := Z }) (f := .id) ⟨v.2, z, by simp, by simpa, by simp⟩ (by simp) (t.mono inf_le_right le_rfl)).symm
  · exact (Submodule.map_sup ..).trans_le (sup_le (Submodule.map_le_iff_le_comap.2 inf_le_right) (h.bot.trans l))
  · dsimp only; rw [← sup_eq_right.2 l, ← sup_assoc, ← sup_assoc, h.sub]

theorem exists_base (d : Domain 𝕜 Y) (r : Y ⊆ region P R) : ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra 𝕜.int 𝒜) (_ : Algebra.FiniteType 𝕜.int 𝒜)
    (j : 𝒜 →ₐ[𝕜.int] P → Cl) (ζ : Var P → 𝒜), (∀ a, j a ∈ Integral 𝕜 Y) ∧ (∀ v, j (ζ v) = fun z => (ℓ : Cl) ^ R * coord z v) ∧
      ∀ φ : 𝒜 →ₐ[𝕜.int] Cl, (∀ a, ‖φ a‖₊ ≤ 1) → ∃ z ∈ Y, ∀ a, φ a = j a z := by
  obtain ⟨A, m⟩ := d.exists_isModel
  let B := A ⊔ Algebra.adjoin 𝕜.int (.range fun v (z : P) => (ℓ : Cl) ^ R * coord z v)
  have l : B ≤ Integral 𝕜 Y := sup_le m.le <| Algebra.adjoin_le <| Set.range_subset_iff.2 fun v =>
    ⟨(isFn_const (pow_mem (natCast_mem 𝕜 ℓ) R)).mul (isFn_coord v), fun z m => by simpa using inv_mul_le_one_of_le₀ ((r m).1 v) zero_le⟩
  have k := m.extend (B := B) le_sup_left (m.fg.sup (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)) fun _ m => (l m).1
  exact ⟨B, inferInstance, inferInstance, B.fg_iff_finiteType.1 k.fg, B.val, fun v => ⟨_, Algebra.mem_sup_right (Algebra.subset_adjoin ⟨v, rfl⟩)⟩, fun a => l a.2, fun _ => rfl,
    fun φ h => (k.point φ h).imp fun _ h => ⟨h.1.1, h.2⟩⟩

structure Layout (F : L.Family ζ) (o : Orders ι α) (Θ : σ → Set (α → MvPowerSeries ι Cl)) (θ u : ℝ) extends Space σ where
  unit : toSpace.HasUnit fun i => u * σ.N i ^ card ι
  Rel : Type
  [finite : Fintype Rel]
  f (i : σ) : Row i → α → F.E
  rel (i : σ) : Rel → Row i → Row i → 𝒜
  rows (i : σ) : Rows (fun a => jetIdeal F.T o.w (depth θ i) (o.ν a * σ.N i)) (f i) (rel i)
  p (i : σ) : Option α → Row i → α → MvPolynomial ι 𝕜.int
  gen (i : σ) : Option α → Row i → Row i → 𝒜
  near (i b c a) : ∑ r, gen i b c r • f i r a - (p i b c a).aeval (F.u ∘ L.x) ∈ jetIdeal F.T o.w (depth θ i) (o.ν a * σ.N i)
  span_eq : ∀ᶠ i in σ.𝒰, ∀ b, ∀ 𝕜' ≥ 𝕜, ∀ Z : α → Submodule 𝕜'.int (MvPowerSeries ι Cl), (∀ a j, ∀ g ∈ integralSeries₃ ι 𝕜', X j ^ (L.M * depth θ i) * g ∈ Z a) →
    span 𝕜'.int (.range fun r a => MvPolynomial.aeval X (p i b r a)) ⊔ .pi .univ Z = span 𝕜'.int (part b '' Θ i) ⊔ .pi .univ Z

attribute [instance] Layout.finite

variable [Nonempty ι] {F : L.Family ζ}

theorem nonempty_layout [Algebra.FiniteType 𝕜.int 𝒜] (h : ∀ φ : 𝒜 →ₐ[𝕜.int] Cl, (∀ a, ‖φ a‖₊ ≤ 1) → L.Good (φ ∘ ζ)) (m : HasIntegralCoeffs 𝕜 Θ) (p : 0 < u) (t : 0 ≤ θ) :
    Nonempty (Layout F o Θ θ u) := by
  classical
  have := Algebra.FiniteType.isNoetherianRing 𝕜.int 𝒜
  obtain ⟨b, B⟩ := F.exists_finset h
  obtain ⟨s, l, big⟩ := ((eventually_gt_atTop b.card).and ((tendsto_natCast_atTop_atTop.atTop_mul_const o.mass_pos).eventually_gt_atTop (card α * (L.M * θ) ^ card ι))).exists
  obtain ⟨Rel, _, H⟩ := exists_rows (α := α) o.w_pos F.solves.regular b B l
  choose f rel rows using fun i : σ => H (depth θ i) (o.ν · * σ.N i)
  let R (i) := Σ a, Fin s × low o.w (o.ν a * σ.N i)
  have T : Tendsto (fun i => (card (R i) / σ.N i ^ card ι : ℝ)) σ.𝒰 (𝓝 (s * o.mass)) := by
    simp only [R, Orders.mass, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_sum, Nat.cast_mul, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
    refine tendsto_finsetSum _ fun a _ => .const_mul _ ?_
    obtain p | p := lt_or_ge 0 (o.ν a)
    · rw [posPart_eq_self.2 p.le]; exact tendsto_card_low' o.w_pos (tendsto_N σ) (tendsto_order ..) p
    have (i : σ) : low o.w (o.ν a * σ.N i) = ∅ := Finset.eq_empty_of_forall_notMem fun d m =>
      ((mem_low o.w_pos).1 m).not_ge ((mul_nonpos_of_nonpos_of_nonneg p (Nat.cast_nonneg _)).trans (weight_nonneg o.w_pos d))
    simp [this, posPart_eq_zero.2 p]
  have U : Tendsto (fun i => card (R i) / (u * σ.N i ^ card ι)) σ.𝒰 (𝓝 (s * o.mass / u)) := by simpa only [div_div, mul_comm u] using T.div_const u
  have pos : 0 < s * o.mass / u := div_pos (mul_pos (mod_cast l.pos) o.mass_pos) p
  obtain ⟨poly, ne⟩ := exists_space p pos U
  have c : ∀ᶠ i in σ.𝒰, card α * (L.M * depth θ i) ^ card ι ≤ card (R i) := by
    filter_upwards [((((tendsto_depth t).const_mul _).pow _).const_mul _).eventually_lt T big, N_pos σ] with i l n
    rw [← mul_div_assoc, div_pow, ← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)] at l; exact_mod_cast l.le
  obtain ⟨q, Q⟩ := skolem.1 (c.mono fun i c => Classical.skolem.1 fun b => exists_truncations (S := part b '' Θ i) (Set.forall_mem_image.2 fun f n => part_mem (m i f n) b) c)
  choose gen near using fun i b c => (rows i).onto fun a => (q i b c a).aeval (F.u ∘ L.x)
  exact ⟨⟨R, ⟨_, poly⟩, ne, _, pos⟩, U, Rel, f, rel, rows, q, gen, near, Q⟩

namespace Layout

variable (M : Layout F o Θ θ u) {j : 𝒜 →ₐ[𝕜.int] P → Cl} (int : ∀ a, j a ∈ Integral 𝕜 Y)

abbrev motion : Motion σ (Option α) Y :=
  ⟨M.toSpace, fun b z i => .of fun r c => j (M.gen i b c r) z, M.Rel, fun k z i => .of fun r c => j (M.rel i k c r) z, 𝕜, Sum.rec (fun _ _ _ _ => int _) fun _ _ _ _ => int _⟩

variable [Algebra 𝒜 𝕜'.int] {z : P} (m : z ∈ Y) (e : ∀ a, j a z = algebraMap 𝒜 𝕜'.int a) {y : Var P → Cl} {φ} (h : F.IsValue 𝕜' y φ) (g : L.Good y) (n : HasIntegralCoeffs 𝕜 Θ)

def ker (φ : F.E →+* MvPowerSeries ι Cl) (τ : Tub 𝕜' ι) (η : ℝ) (i : σ) : Submodule 𝕜'.int (M.Row i → Cl) :=
  𝕜'.cube _ 1 ⊓ (Submodule.pi .univ fun a => τ.cut o.w (depth θ i) ((o.ν a - η) * σ.N i)).comap (F.rowMap 𝕜' φ (M.f i))

include e

theorem valid (u D i) : (((M.motion int).fibre m).conf 𝕜' u D i).Valid :=
  have (a : 𝒜) : j a z ∈ 𝕜'.int := e a ▸ Subtype.prop _
  ⟨Fibre.bot_le_top fun _ _ _ => this _, fun _ => columns_le_one.2 fun _ _ => this _⟩

include h g n

theorem hom (v) : ∀ᶠ i in σ.𝒰, (((M.motion int).fibre m).conf 𝕜' v (depth θ i) i).Hom (sys o.w o.ν (fun _ => L.tube y 𝕜') Θ u (depth θ i) i) (F.rowMap 𝕜' φ (M.f i)) := by
  filter_upwards [M.span_eq] with i s
  have top : (𝕜'.cube _ 1).map (F.rowMap 𝕜' φ (M.f i)) ≤ .pi .univ fun _ => (L.tube y 𝕜').E.toSubmodule := Submodule.map_le_iff_le_comap.2 fun _ m a _ => h.rowMap_mem m a
  have ev (p : MvPolynomial ι 𝕜.int) : φ (p.aeval (F.u ∘ L.x)) = p.aeval X := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply _ 𝒜, h.const, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
      exact congrArg _ ((e _).symm.trans (congrFun (j.commutes c) z))
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ i a => simp [a, h.u, L.u_x]
  have col (x : M.Row i → 𝒜) (a) : F.rowMap 𝕜' φ (M.f i) (fun r => j (x r) z) a = φ (∑ r, x r • M.f i r a) := by simp only [e, h.rowMap]
  refine ⟨(M.valid int m e ..).2, (valid_sys (fun _ => L.isTube h.le h.mem g) (n.mono h.le)).1, top, ?_, fun b => Eq.trans ?_ (s b 𝕜' h.le _ fun a k f m => ?_)⟩
  · dsimp only; rw [Submodule.map_sup, cube_eq_smul, map_pointwise_smul]
    exact sup_le ((smul_mono_right _ top).trans (smul_sys_le (Θ := Θ) (u := u) (τ := fun _ => L.tube y 𝕜'))) <| Submodule.map_le_iff_le_comap.2 <| iSup_le fun k =>
      columns_le.2 fun c a _ => Set.mem_of_eq_of_mem (col (M.rel i k c) a) (h.mem_cut (((M.rows i).ker _).2 (subset_span ⟨(k, c), rfl⟩) a))
  · dsimp only; rw [columns, map_span, ← Set.range_comp]
    exact span_sup_congr fun c a _ => Set.mem_of_eq_of_mem (by rw [map_sub, ev, ← col]; rfl) (h.mem_cut (M.near i b c a))
  · simpa [int_smul, smul_pow, pow_mul, smul_inv_smul₀ (pow_ne_zero (depth θ i) ell_ne)] using smul_mem_cut (τ := L.tube y 𝕜') (w := o.w) (D := depth θ i) (t := o.ν a * σ.N i)
      (Algebra.mem_sup_right (mul_mem (pow_mem (subset_ring (L.small k)) (depth θ i)) (integralSeries_le_ring m)))

theorem close (p : 0 < u) : Close (((M.motion int).fibre m).conf 𝕜' fun i => u * σ.N i ^ card ι) (sys o.w o.ν (fun _ => L.tube y 𝕜') Θ u) θ 0 := by
  obtain ⟨c, H⟩ := h.exists_ker (α := α) (Rel := M.Rel)
  refine close_of_tendsto (e := fun i => card (M.Row i) * c) (g := card ι) p (.of_forall fun _ => ⟨M.valid int m e .., valid_sys (fun _ => L.isTube h.le h.mem g) (n.mono h.le)⟩)
    ((M.unit.mul ((tendsto_const_nhds (x := u * c)).div_atTop (tendsto_N σ))).congr fun i => by field_simp) (by simp)
    ((M.hom int m e h g n fun i => u * σ.N i ^ card ι).mono fun i k => ?_)
  refine k.near_of_onto (h.rowMap_onto (M.rows i)) (Thin.torsion (X := 𝕜'.cube _ 1) (c := ℓ ^ c) ((thin_cube _ _ c).mono le_rfl (le_sup_of_le_left (cube_eq_smul ..).le))
    ((thin_cube ..).mono le_rfl le_sup_left).fin (M.valid int m e (fun _ => 0) ..).1 inf_le_left fun x k => H (M.rows i) _ (fun k c => ?_) x k.1 fun a => k.2 a trivial)
  simp only [← e]; exact mem_sup_right (mem_iSup_of_mem k (col_mem _ c))

theorem close_spared [Nonempty α] (p : 0 < u) (t : 0 ≤ θ) (q : 0 ≤ η) {s : M.End} (k : IsInt s) (c : ∀ i, 𝕜'.columns (s i) = M.ker φ (L.tube y 𝕜') η i) :
    Close (((M.motion int).spared m k).conf 𝕜' fun i => u * σ.N i ^ card ι) (sys o.w o.ν (fun _ => L.tube y 𝕜') Θ u) θ (θ * η * ((L.tube y 𝕜').degree / u * o.C)) := by
  have τ (_ : α) := L.isTube h.le h.mem g
  obtain ⟨d, _, T, l, thin⟩ := o.exists_thin (σ := σ) τ (fun _ => rfl) t q
  have bot (D i) : (((M.motion int).spared m k).conf 𝕜' (fun i => u * σ.N i ^ card ι) D i).bot =
      M.ker φ (L.tube y 𝕜') η i ⊔ (((M.motion int).fibre m).conf 𝕜' (fun i => u * σ.N i ^ card ι) D i).bot := by
    dsimp only; rw [iSup_option, ← c, sup_left_comm]; rfl
  have V (D i) := M.valid int m e (fun i => u * σ.N i ^ card ι) D i
  have v (ν i) : (sys o.w ν (fun _ : α => L.tube y 𝕜') Θ u (depth θ i) i).Valid := valid_sys τ (n.mono h.le)
  refine close_of_tendsto p (.of_forall fun i => ⟨⟨?_, fun b => (V (depth θ i) i).2 b⟩, v _ i⟩) T (l.trans_eq (by field_simp)) ?_
  · rw [bot]; exact sup_le inf_le_left (V (depth θ i) i).1
  filter_upwards [M.hom int m e h g n fun i => u * σ.N i ^ card ι] with i H
  have := H.near_ker (v _ i) (h.rowMap_onto (M.rows i)) (Submodule.pi_mono fun a _ => cut_anti (by gcongr; linarith)) (v (o.ν · - η) i).1 (thin i) (bot (depth θ i) i)
  exact this

omit h g n in
theorem trivial {tay Φ C} (h : F.IsTaylor 𝕜' y tay Φ) (E : ∀ a, tay a = rescale (fun _ => (ℓ : Cl) ^ C) (taylor z (j a))) {W ε : ℝ} (p : 0 < W) (l : ∀ i, o.w i ≤ W) (q : 0 ≤ ε)
    {s : M.End} {i} (c : 𝕜'.columns (s i) = M.ker (constantCoeff.comp Φ) (L.tube y 𝕜') η i) : ∃ U, (M.motion int).Trivial C (η / W) ε z s 𝕜' i U := by
  obtain ⟨U, one, ent, H⟩ := h.exists_trivial (M.rows i) p.le l
  have (A : M.Row i → M.Row i → 𝒜) (q : M.Row i → α → MvPolynomial ι 𝕜.int)
      (m : ∀ c a, ∑ r, A c r • M.f i r a - (q c a).aeval (F.u ∘ L.x) ∈ jetIdeal F.T o.w (depth θ i) (o.ν a * σ.N i)) {d : Var P →₀ ℕ} (k : d.degree < η / W * σ.N i) :
      𝕜'.columns ((U * Deform.expand C z fun z => .of fun r c => j (A c r) z).map (·.coeff d)) ≤ 𝕜'.columns (.of fun r c => j (A c r) z) ⊔ 𝕜'.columns (s i) := by
    simp only [Deform.expand, Matrix.of_apply, ← E]
    obtain rfl | n := eq_or_ne d 0
    · refine le_sup_of_le_left (congrArg _ ((Matrix.map_mul (f := constantCoeff)).trans ?_)).le
      rw [show U.map constantCoeff = 1 from one, one_mul]; ext; simp [h.zero, e]
    refine le_sup_of_le_right (columns_le.2 fun r => c.ge (And.imp_right (fun m a k' => cut_anti ?_ (m a k')) (H (A r) (q r) (m r) d n)))
    rw [div_mul_eq_mul_div, lt_div_iff₀ p] at k; linarith
  exact ⟨U, ⟨0, by simpa using mul_nonneg q (σ.N i).cast_nonneg, by simpa using one⟩, ent, fun b _ k => (this _ _ (M.near i b) k).trans (sup_le_sup_left le_sup_left _),
    fun b _ k => (this (M.rel i b) 0 (fun c a => by simpa using ((M.rows i).ker _).2 (subset_span ⟨(b, c), rfl⟩) a) k).trans
      (sup_le (le_sup_of_le_right (le_iSup_of_le b le_rfl)) le_sup_left)⟩

end Layout

theorem Pencil.exists_motion [Nonempty α] (L : Pencil 𝕜 ι (Var P)) (o : Orders ι α) (d : Domain 𝕜 Y') (r : Y' ⊆ region P R) (s : ∀ z ∈ Y, disc z ((ℓ : ℝ≥0)⁻¹ ^ (R + 1)) ⊆ Y')
    (g : ∀ z ∈ Y', L.Good ((ℓ : Cl) ^ R • coord z)) (n : HasIntegralCoeffs 𝕜 Θ) (p : 0 < u) (t : 0 ≤ θ) (q : 0 < η) :
    ∃ M : Motion σ (Option α) Y, (M.HasUnit fun i => u * σ.N i ^ card ι) ∧ ∃ C, ∃ η' > 0, ∀ z (m : z ∈ Y), ∀ 𝕜' ≥ 𝕜, 𝕜'.Has z →
      Close ((M.fibre m).conf 𝕜' fun i => u * σ.N i ^ card ι) (sys o.w o.ν (fun _ => L.tube ((ℓ : Cl) ^ R • coord z) 𝕜') Θ u) θ 0 ∧
      ∃ (s : M.End) (k : IsInt s), (∀ ε ≥ 0, ∀ i, ∃ U, M.Trivial C η' ε z s 𝕜' i U) ∧ Close ((M.spared m k).conf 𝕜' fun i => u * σ.N i ^ card ι)
        (sys o.w o.ν (fun _ => L.tube ((ℓ : Cl) ^ R • coord z) 𝕜') Θ u) θ (θ * η * ((L.tube ((ℓ : Cl) ^ R • coord z) 𝕜').degree / u * o.C)) := by
  obtain ⟨𝒜, _, _, _, j, ζ, int, val, pt⟩ := exists_base d r
  obtain ⟨F⟩ := L.nonempty_family ζ
  obtain ⟨M⟩ := nonempty_layout (F := F) (o := o) (fun φ h => let ⟨z, m, e⟩ := pt φ h; by convert g z m; ext; simp [e, val]) n p t
  have sub {z} (m : z ∈ Y) : z ∈ Y' := s z m fun _ => by simp
  have int' (a) : j a ∈ Integral 𝕜 Y := ⟨(int a).1, fun z m => (int a).2 z (sub m)⟩
  obtain ⟨W, pos, le⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (o.w i))).exists
  refine ⟨M.motion int', M.unit, L.C + (R + 1), η / W, div_pos q pos, fun z m 𝕜' l has => ?_⟩
  let tay : 𝒜 →+* MvPowerSeries (Var P) Cl := (rescale fun _ => (ℓ : Cl) ^ (L.C + (R + 1))).comp ((taylorHom 𝕜 z).comp (j.toRingHom.codRestrict (Fn 𝕜 P) fun a => mem_Fn.2 (int a).1))
  have E (a) : tay a = rescale (fun _ => (ℓ : Cl) ^ (L.C + (R + 1))) (taylor z (j a)) := rfl
  have co (a d) : coeff d (tay a) = ((ℓ : Cl) ^ (L.C + (R + 1))) ^ d.degree * coeff d (taylor z (j a)) := by
    rw [E, coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl
  have mem (a d) : coeff d (tay a) ∈ 𝕜'.int := co a d ▸ ⟨mul_mem (pow_mem (pow_mem (natCast_mem ..) _) _) (((int a).1.mono l).coeff_mem has d), by
    grw [nnnorm_mul, nnnorm_pow, nnnorm_pow, nnnorm_ell, small_anti le_add_self, mul_comm]
    exact ((int a).1.cauchy (by
      grw [mem_region_iff_height.1 (r (sub m)), pow_succ', inv_pow, inv_mul_cancel_right₀ (pow_pos ell_pos _).ne']
      exact inv_lt_one_of_one_lt₀ one_lt_ell : (ℓ : ℝ≥0)⁻¹ ^ (R + 1) * height z < 1)).1 (fun y k => (int a).2 y (s z m k)) d⟩
  let : Algebra 𝒜 𝕜'.int := ((constantCoeff.comp tay).codRestrict 𝕜'.int (mem · 0)).toAlgebra
  have e (a) : j a z = algebraMap 𝒜 𝕜'.int a := ((co a 0).trans (by simp [(int a).1.constantCoeff_taylor])).symm
  have rC (a : Var P → Cl) (c) : rescale a (.C c) = .C c := (rescaleAlgHom_apply ..).symm.trans ((rescaleAlgHom a).commutes c)
  have rX (a : Var P → Cl) (v) : rescale a (X v) = .C (a v) * X v := by classical ext d; by_cases e : d = .single v 1 <;> simp [coeff_X, e]
  obtain ⟨Φ, h⟩ := F.exists_isTaylor (z := (ℓ : Cl) ^ R • coord z) (n := R + 1 + R) l (fun _ => rfl) mem (fun c => by rw [E, j.commutes]; exact (congrArg _ (taylor_const z c.1)).trans (rC ..))
    fun v => by
      rw [E, val, (isFn_coord (𝕜 := 𝕜) v).taylor_const_mul, taylor_coord, smul_eq_C_mul, map_mul, map_add, rC, rC, rX]; simp; ring
  choose s c using fun i => exists_columns (inf_le_left : M.ker (constantCoeff.comp Φ) (L.tube ((ℓ : Cl) ^ R • coord z) 𝕜') η i ≤ _) (one_mem _)
  exact ⟨M.close int' m e h.value (g z (sub m)) n p, s, ⟨𝕜', .of_forall fun i => columns_le_one.1 ((c i).trans_le inf_le_left)⟩,
    fun ε q i => M.trivial int' e h E pos le q (c i), M.close_spared int' m e h.value (g z (sub m)) n p t q.le _ c⟩

end SteinbergForms.Deform.Tube
