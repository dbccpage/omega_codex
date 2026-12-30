import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.TightFactorSum

noncomputable section
namespace SteinbergForms.Canonical.Map
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergForms.Twigs SteinbergForms.Sections Filling
open GaussianFoundations.Laurent (Op)
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg ample_std)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι : Type} [Fintype ι] [MulAction G P] {S : Variety Ω G P} [S.Smooth] {v : S.Var} (X : Setup v)
  {U Z Z' : Set Site} {w ε θ : ℝ} {Φ : Width →L[ℝ] Width} {ρ : Option ι → ℕ → Fn v}
set_option linter.unusedSectionVars false

variable (U w ρ) in
def Setup.Splits : Prop := ∀ {L f}, (∀ s, w < X.forms.width L s) → Disjoint U (X.forms.sites L) → f ∈ X.forms.Hom 1 L → On Uᶜ f.graph →
  ∃ p : ι → _, (∀ o, p o ∈ X.forms.Hom 1 L ∧ (1 - limFn (ρ (some o))) * p o = 0) ∧ (f - ∑ o, p o) * limFn (ρ none) = 0

open Stage Stage.Sections in
theorem Setup.exists_splits {l B ψ rel π} {Q : ℕ → Prop} (late : Late v.toGround w l B ψ rel) (proj : ∀ i, Projections v (sheaf B ψ (rel i)) (π i)) (bad : ∃ᶠ k in l, Q k) :
    ∃ (k : ℕ → ℕ) (U : Set Site), U.Countable ∧ (∀ s, Q (k s)) ∧ letI ρ (o s) : Fn v := ⟨(π : ℕ → _) (k s) o, (proj _).field o⟩; (∀ o, Terms U (ρ o)) ∧ X.Splits U w ρ := by
  obtain ⟨U, u, lies, on⟩ : ∃ U : Set Site, U.Countable ∧ (∀ i, (sheaf B ψ (rel i)).LiesOn U) ∧ ∀ i o, On U (π i o).graph := by
    obtain ⟨U, u, p⟩ := exists_on_family rel
    obtain ⟨V, c, q⟩ := exists_on_family fun x : _ × _ => (π x.1 x.2).graph
    exact ⟨_, B.countable.union (u.union c), fun i => ⟨fun _ => Set.subset_union_left, On.inr (On.inl (p i))⟩, fun i o => On.inr (On.inr (q (i, o)))⟩
  obtain ⟨k, bad, star⟩ := exists_hasStar (X := outer v) (fun _ => sheaf B ψ ⊥) (fun k _ => rel k) ((B.width_pos 0).trans_le (late.within.width () 0).2) u (fun k _ => lies k)
    fun _ _ _ z d i => (late.split (fun _ => v.pt) u lies z d i).mono fun _ h ε p => (bad.and_eventually (h ε p)).exists
  refine ⟨k, U, u, bad, fun o => ⟨fun _ => on _ o⟩, fun {L f} wide d m o => ?_⟩
  obtain ⟨p, h⟩ := star.splits u (fun i => lies (k i)) X.forms wide d m o
  let ρ (o) := limOp (hyperfilter ℕ) fun i => π (k i) o
  refine ⟨p, fun o => ⟨(h o).1, show (1 - ρ (some o)) * p o = 0 from ?_⟩, ?_⟩
  · rw [sub_mul, one_mul, idem_mul (by rw [← map_mul]; exact congrArg _ (funext fun i => (proj _).idem _)) ((h o).2.1.trans_eq _), sub_self]
    simp only [ρ, range_limOp, (proj _).part]; rfl
  · have le : (ρ none).range ≤ (f - ∑ o, p o).ker := by simp only [ρ, range_limOp, (proj _).sum, (proj _).part, ultralimit_sup]; exact sup_le (h _).2.2 (h _).2.2
    exact DFunLike.ext _ _ fun z => Op.mem_ker.1 (le (x := fun _ => ρ none z) (by simp))

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {I : Type} [Countable I] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)}
  {C : ∀ i, StretchedReading₂ v (Y i)} {M : I → ℝ} {D E : Filling.Divisor n} {F F' u : BoundedOperatorFamily fun j : ℕ × I => Y j.2} {X}

variable (𝒰 C M) in
def StretchedReading₂.Bounded : Prop := ∀ x, ∀ ε > 0, ∃ t, ∀ᶠ i in 𝒰, ((Y i).gauss.mean fun y => tail (t * M i) ((C i).op x y)) ≤ ε

theorem StretchedReading₂.Bounded.tight (h : StretchedReading₂.Bounded 𝒰 C M) (x) : (pull 𝒰 C x).Tight M := ⟨_, rfl, fun ε p => by
  choose t k using fun s => h (x s) ε p; exact ⟨t, eventually_curry_iff.2 (.of_forall k)⟩⟩

variable (C M ρ D) in
def Splitter (x : Germs (double 𝒰) fun j => Y j.2) : Prop := ∃ p : ι → Germs (double 𝒰) fun j => Y j.2,
  (∀ o, (p o).Tight M ∧ (p o).IsForm (fun _ => D) ∧ pull 𝒰 C (1 - ρ (some o)) * p o = 0) ∧ (x - ∑ o, p o) * pull 𝒰 C (ρ none) = 0

theorem Splitter.sum {α : Type} [Fintype α] {x : α → Germs (double 𝒰) fun j => Y j.2} (pos : ∀ i, 0 < M i) (h : ∀ a, Splitter ρ C M D (x a)) : Splitter ρ C M D (∑ a, x a) := by
  choose p h e using h
  exact ⟨fun o => ∑ a, p a o, fun o => ⟨Finset.sum_induction _ _ (fun _ _ => .add pos) (by simpa using tight_form (l := double 𝒰) (M := M) (Y := fun j : ℕ × I => Y j.2) (a := 0) (by simp)) fun a _ => (h a o).1,
    .sum (h · o |>.2.1), by simp only [Finset.mul_sum, h, Finset.sum_const_zero]⟩, by rw [Finset.sum_comm, ← Finset.sum_sub_distrib]; simp only [Finset.sum_mul, e, Finset.sum_const_zero]⟩

set_option maxHeartbeats 800000 in
theorem Setup.Splits.mul (h : X.Splits U w ρ) (bounded : StretchedReading₂.Bounded 𝒰 C M) (oρ : ∀ o, Terms U (ρ o)) {a b} (f : X.Factor Z a 𝒰 C (fun _ => D) F) (g : X.Factor Z' b 𝒰 C (fun _ => E) F')
    (tight : (form (double 𝒰) F * form _ F').Tight M) (wide : ∀ k, w < a k + b k) (pa : a.Pos) (pb : b.Pos) (d : Disjoint U Z) (d' : Disjoint (U ∪ Z) Z') (z : Z.Countable) (z' : Z'.Countable) :
    Splitter ρ C M (D + E) (form (double 𝒰) F * form _ F') := by
  obtain ⟨L, A, y, γ, e, a, c, B, line, width, ⟨_, _, degree⟩, ⟨sA, sL⟩, my, unit, ⟨oy, oγ, oe⟩, on, forms, mult, eq⟩ := f
  obtain ⟨L', A', y', γ', e', a', c', B', line', width', ⟨_, _, degree'⟩, ⟨sA', sL'⟩, my', unit', ⟨oy', oγ', oe'⟩, on', forms', mult', eq'⟩ := g
  obtain ⟨d', zz⟩ := Set.disjoint_union_left.1 d'
  obtain ⟨sL, dL⟩ := Set.subset_sdiff.1 sL
  obtain ⟨sL', dL'⟩ := Set.subset_sdiff.1 sL'
  have apart := zz.mono sL sL'
  have γZ := oγ.mono (Set.union_subset sL sA); have γZ' := oγ'.mono (Set.union_subset sL' sA')
  have yZ := oy.mono Set.sdiff_subset; have yZ' := oy'.mono Set.sdiff_subset
  have offA := (zz.mono_left sA).subset_compl_left
  obtain ⟨p, mp, fixes⟩ := h (L := L * L') (fun s => by simpa [X.forms.width_mul, width, width'] using wide s.2) (X.forms.sites_mul .. ▸ (d.mono_right sL).union_right (d'.mono_right sL'))
    (X.mul_mem (X.forms.isLine_mul.2 ⟨line, line', apart⟩) my my' (yZ.mono (zz.mono_right sL').subset_compl_right).lim)
    (op_mul (yZ.mono d.subset_compl_left).lim (yZ'.mono d'.subset_compl_left).lim)
  obtain ⟨r, s, ms, gen⟩ := X.exists_gens line line' apart (width ▸ (pa ·.2 |>.le)) (width' ▸ (pb ·.2)) ((z.mono sA).union z') (dL.union_right (zz.mono_left sL))
  have os {W} (k : W ⊆ A ∪ Z') (l) := (ms l).2.mono (Set.compl_subset_compl.2 k)
  choose x mx sum using fun o => gen _ (mp o).1
  obtain ⟨σ, t, same, mt⟩ := X.exists_move (x := Sum.elim ![y, y'] (Sum.elim s ρ)) (f := fun k : ι × _ => x k.1 k.2) ((z.mono sA).union (z'.mono sA'))
    (Sum.rec (Fin.forall_fin_two.2 ⟨oy.mono (Set.disjoint_sdiff_left.union_right (zz.mono Set.sdiff_subset sA')).subset_compl_right,
      oy'.mono ((zz.mono sA Set.sdiff_subset).union_left Set.disjoint_sdiff_right).subset_compl_left⟩)
      (Sum.rec (os (Set.union_subset_union_right _ sA')) fun o => (oρ o).mono ((d.mono_right sA).union_right (d'.mono_right sA')).subset_compl_right)) (fun _ => mx ..) fun _ => by
        rw [X.sites_one, Set.empty_union]; exact (zz.mono sA sL').union_left dL'.symm
  have ot {W} (k : W ⊆ A ∪ A') (l) := (mt l).2.2.mono (Set.compl_subset_compl.2 k)
  simp only [Sum.forall, Fin.forall_fin_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at same
  have moved (o) : limFn (∑ l, s l * t (o, l)) = σ • p o := by simp only [sum, map_mul, map_sum, smul_mul', Finset.smul_sum, same, (mt _).1]
  have oa := on_form (l := double 𝒰) (on · · |>.1); have oc := on_form (l := double 𝒰) (on · · |>.2)
  have oa' := on_form (l := double 𝒰) (on' · · |>.1); have oc' := on_form (l := double 𝒰) (on' · · |>.2)
  obtain ⟨R, comm, swap⟩ : ∃ R, Commute (pull 𝒰 C (ρ none)) R ∧ ∀ {s t}, Terms Z'ᶜ s → Terms Aᶜ t →
      pull 𝒰 C (γ * s * e) * form _ a * (pull 𝒰 C (γ' * t * e') * form _ a') * form _ c * form _ c' = pull 𝒰 C (γ * γ') * pull 𝒰 C (s * t) * R := by
    have o := (oρ none).pull 𝒰 C
    refine ⟨_, (o.commute (oe'.pull 𝒰 C) (d'.mono_right sA')).mul_right <| (o.commute (oe.pull 𝒰 C) (d.mono_right sA)).mul_right <| (o.commute oa (d.mono_right sA)).mul_right <|
      (o.commute oa' (d'.mono_right sA')).mul_right <| (o.commute oc d).mul_right (o.commute oc' d'), fun {s t} os ot => ?_⟩
    have x := (((γZ'.mono offA).mul ot).mul (oe'.mono (sA'.trans offA))).pull 𝒰 C
    rw [map_mul _ _ e, mul_assoc (pull _ _ (γ * s)), mul_assoc (pull _ _ (γ * s)), (((oe.pull 𝒰 C).commute x disjoint_compl_right).mul_left (oa.commute x disjoint_compl_right)).left_comm]
    simp only [map_mul, mul_assoc, ((os.pull 𝒰 C).commute (γZ'.pull 𝒰 C) disjoint_compl_left).left_comm]
  have prod : form (double 𝒰) F * form _ F' = pull 𝒰 C (γ * γ') * pull 𝒰 C (y * y') * R := by
    rw [← swap (yZ.mono zz.subset_compl_right) (yZ'.mono offA), ← eq, ← eq']
    simp only [map_mul (form _), mul_assoc (G := Germs _ _), (oc.commute (((γZ'.mul yZ').mul (oe'.mono sA')).pull 𝒰 C) zz).left_comm, (oc.commute oa' (zz.mono_right sA')).left_comm]
  replace unit : IsUnit (limFn (γ * γ' * (y * y'))) := by simpa only [map_mul] using (unit.1.mul unit'.1).mul (unit.2.mul unit'.2)
  obtain ⟨i, inv, -⟩ := exists_limFn (v := v) (x := unit.unit⁻¹.1) (op_inv (mem_limOp ((γ * γ' * (y * y')) · |>.2))) Set.countable_empty (by simp)
  replace tight := (bounded.tight i).mul tight
  rw [prod, ← mul_assoc, ← map_mul, ← map_mul, pull_eq (y := 1) (by rw [map_mul, inv, unit.val_inv_mul, _root_.map_one]), _root_.map_one, one_mul] at tight
  refine ⟨fun o => pull 𝒰 C (γ * γ') * pull 𝒰 C (∑ l, s l * t (o, l)) * R, fun o => ⟨((bounded.tight _).mul (bounded.tight _)).mul tight, ?_, ?_⟩, ?_⟩
  · beta_reduce; rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine .sum fun l => ?_
    rw [← swap (os Set.subset_union_right l) (ot Set.subset_union_left _)]
    convert (((mult (ms l).1 (os Set.subset_union_left l)).mul (degree' · |>.1) (mult' (mt (o, l)).2.1 (ot Set.subset_union_right _))).mul (degree · |>.2)
      (Poles.of_mem (.of_forall (forms · |>.2.1))).isForm).mul (degree' · |>.2) (Poles.of_mem (.of_forall (forms' · |>.2.1))).isForm using 1
    ext1; simp only [Pi.add_apply]; abel
  · rw [← mul_assoc, ((Terms.pull 𝒰 C (x := 1 - ρ (some o)) ⟨fun s => op_sub op_one ((oρ _).on s)⟩).commute (((γZ.mono d.subset_compl_left).mul (γZ'.mono d'.subset_compl_left)).pull 𝒰 C) disjoint_compl_right).left_comm,
      ← map_mul _ (1 - _), pull_eq (x := (1 - _) * _) (y := 0) (by
        simpa only [map_mul, map_sub, _root_.map_one, map_zero, moved, smul_mul', smul_sub, smul_one, smul_zero, same] using congr(σ • $((mp o).2)))]
    simp
  rw [prod, ← Finset.sum_mul, ← Finset.mul_sum, ← sub_mul, ← mul_sub, ← comm.right_comm, mul_assoc (pull _ _ (γ * γ')), ← map_sum, ← map_sub, ← map_mul _ (_ - _),
    pull_eq (x := (_ - _) * _) (y := 0) (by
      rw [map_mul, map_sub, map_sum]; simpa only [map_mul, map_zero, moved, smul_mul', smul_sub, Finset.smul_sum, smul_zero, same] using congr(σ • $fixes))]
  simp

theorem excess_preimage_ker_le_of_commute {K : Lin} [Tensor K] {u d b h a : K.Map Unit Unit} (c : K.Map Unit Unit) (comm : Commute a u) :
    exc ((u * d * c).preimage a.ker) ((u * d - b) * c).ker ≤ 1 - rk u.range + rk (u * d - b - h * a * d).range := by
  rw [← Lin.Map.rk_image, show (u * d - b) * c = h * (a * d * c) + (u * d - b - h * a * d) * c by noncomm_ring]
  refine (rk_add_le ..).trans (add_le_add (((congrArg rk (Lin.Map.image_comp ..)).trans_le (Lin.Map.rk_image_le ..)).trans ((rk_mono (b := u.ker) (Lin.Map.image_le_iff.2 fun x m => ?_)).trans ?_))
    ((rk_mono (Lin.Map.image_mono _ le_top)).trans (rk_mul_le ..).1))
  · simpa using congr($comm.eq (d (c x))).symm.trans (by simpa using m : a (u (d (c x))) = 0)
  · exact le_sub_iff_add_le'.2 (by simpa using! (Lifting.rk_image_add u ⊤).le)

set_option maxHeartbeats 800000 in
theorem Splitter.exists_forms {θ : I → ℝ} (h : Splitter ρ C M D (form (double 𝒰) u)) (pos : ∀ i, 0 < M i) (z : ∀ i, (Y i).gauss.height D = 0) (flat : ∀ᶠ j in double 𝒰, Flat (Y j.2) (θ j.2) ε (u j)) (one : ∀ i, 1 ≤ θ i) (p : 0 < ε)
    (oρ : Terms U (ρ none)) (off : ∀ j, Off U (u j)) : ∃ t : ℕ → ℝ, ∀ᶠ j in double 𝒰, ∃ (u : _) (p : ι → (Y j.2).Pt → Bop (K j.2)), Flat (Y j.2) (θ j.2) (ε + ε + ε) u ∧
      (∀ o, (Y j.2).gauss.Vanishes (D + ε • std n 1 + ε • std n 1) (-(t j.1 * M j.2) - 2) (p o) ∧
        ((Y j.2).gauss.mean fun y => exc (Bop.val (p o y)).range ((C j.2).op (1 - ρ (some o) j.1) y).ker) ≤ ε) ∧
      ((Y j.2).gauss.mean fun y => exc ((Bop.val (u y)).preimage ((C j.2).op (1 - ρ none j.1) y).ker) (Bop.val (u y - ∑ o, p o y)).ker) ≤ ε + ε := by
  obtain ⟨P, h, fixes⟩ := h
  obtain ⟨d, md, full, k⟩ := Germs.IsForm.exists_common (h · |>.2.1) .univ
  choose b mb eq using fun o => k o (by simp)
  have pv := ((ample_std (n := n)).smul p).volume_pos
  obtain ⟨η, pη, lt, small⟩ := ((eventually_lt_nhds p).and ((continuousAt_const (y := (ε • std n 1).volume * (1 - ε))).eventually_lt
    ((Filling.Divisor.continuous_volume (-std n 1) (ε • std n 1)).mul (g := fun η => 1 - η - η) (by fun_prop)).continuousAt (by simpa [pv]))).exists_gt
  have (j : ℕ × I) : ∃ c ∈ (Y j.2).forms (η • -std n 1 + ε • std n 1), d j ∈ (Y j.2).forms (0 + η • std n 1) ∧ 1 - η ≤ (Y j.2).gauss.rank (d j) → Flat (Y j.2) 1 ε (d j * c) := by
    refine by_cases (fun h => ?_) fun h => ⟨0, by simp, fun k => (h k).elim⟩
    obtain ⟨c, mc, int, long⟩ := Fibre.exists_saturated (E := η • -std n 1 + ε • std n 1) h.1 (fun _ => by simpa) pη
    rw [show 0 + η • std n 1 + (η • -std n 1 + ε • std n 1) = ε • std n 1 by module] at int long
    have := (η • -std n 1 + ε • std n 1).volume_nonneg
    exact ⟨c, mc, fun _ => ⟨int, le_of_mul_le_mul_left (by dsimp at small; linear_combination long 1 zero_le_one + small.le + (η • -std n 1 + ε • std n 1).volume * h.2) pv⟩⟩
  choose c mc unit using this
  replace unit := ((md η pη).and (full.tendsto.eventually_const_le (sub_lt_self _ pη))).mono unit
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt (mul_pos pv p) ((D + ε • std n 1 + ε • std n 1).volume * Fintype.card ι)
  choose t tail using fun o => Germs.Tight.eventually (M := M) (l := double 𝒰) (f := vals (b o * c)) pδ (show (form _ _).Tight M by
    simpa only [map_mul (form _), ← eq, mul_assoc] using (h o).1.mul (tight_form (a := d * c) (unit.mono fun _ => Flat.deep)))
  have into (o) := (germ_eq_zero.1 ((map_mul (germ _) ..).trans (show pull 𝒰 C (1 - ρ (some o)) * form _ (b o) = 0 by rw [← eq, ← mul_assoc, (h o).2.2, zero_mul]))).eventually_le_const p
  obtain ⟨g, e⟩ := germ_surjective (form _ u - ∑ o, P o)
  have sum := (germ_eq (l := double 𝒰) (f := vals (u * d - ∑ o, b o)) (g := g * (fun j : ℕ × I => (C j.2).op (1 - ρ none j.1)) * vals d)).1 (by
    rw [map_mul (germ _), map_mul (germ _), e]; change form _ _ = _ * pull 𝒰 C (1 - ρ none) * form _ d
    rw [map_sub (pull ..), mul_sub, fixes]; simp [sub_mul, Finset.sum_mul, eq])
  refine ⟨fun s => ∑ o, |t o s|, ?_⟩
  filter_upwards [flat, unit, eventually_all.2 tail, eventually_all.2 into, eventually_all.2 (mb · η pη), sum.eventually_le_const p] with j flat unit tails into mb sum
  replace one := one j.2
  have pθ := one_pos.trans_le one
  obtain ⟨a, last, deep⟩ := exists_trim (D := D + ε • std n 1) (t := (∑ o, |t o j.1|) * M j.2) (fun o => (Y j.2).mul_mem' (mb o) (mc j) (by module)) (by simp [z, Fibre.height_standard]) p
    (le_trans (by
      rw [mul_assoc, ← nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun o m => le_trans (Weight.mono _ fun y => tail_anti _ (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (Finset.single_le_sum (f := (|t · j.1|)) (by simp) m)) (pos _).le)) (tails o)) (Filling.Divisor.volume_nonneg _)) small.le)
  refine ⟨_, _, (flat.mul (unit.mono one_pos one) pθ).mul (last.mono one_pos one) pθ, fun o => ⟨deep o, le_trans (Weight.mono _ fun y => ?_) (into o)⟩, ?_⟩
  · rw [← Lin.Map.rk_image, ← range_mul]
    simpa only [Pi.mul_apply, map_mul Bop.val, mul_assoc] using! (rk_mul_le ((C j.2).op (1 - ρ (some o) j.1) y * Bop.val (b o j y)) (Bop.val (c j y * a y))).1
  refine le_trans (Weight.mono _ fun y => le_of_eq_of_le ?_ (excess_preimage_ker_le_of_commute (u := Bop.val (u j y)) (d := Bop.val (d j y)) (b := Bop.val ((∑ o, b o) j y)) (h := g j y) (Bop.val (c j y * a y))
    (commute_of_on (on_op C (x := 1 - ρ none) ⟨fun s => op_sub op_one (oρ.on s)⟩ j y) (off j y) disjoint_compl_right))) ?_
  · simp only [Pi.mul_apply, Finset.sum_apply, map_mul Bop.val, map_sub Bop.val, map_sum Bop.val, sub_mul, Finset.sum_mul, mul_assoc]; rfl
  rw [Weight.map_add, Weight.map_sub, mean_const]
  exact add_le_add (sub_le_comm.1 (flat.narrow pθ).rank) sum

theorem StretchedReading₂.Steady.exists_splitting {R} (steady : StretchedReading₂.Steady C R) (one : ∀ i, 1 ≤ R i) (pulls : ∀ i, (C i).Pulls Φ) (bounded : StretchedReading₂.Bounded 𝒰 C M) (pos : ∀ i, 0 < M i) {l B ψ rel}
    (late : Late v.toGround w l B ψ rel) (c) (p : 0 < ε) : letI m := (6 * n * (|w| + 1)) • Φ 1
    ∀ᶠ k in l, ∃ t, ∃ θ > 0, ∀ᶠ i in 𝒰, ∃ u p, (Y i).Splitting (fun (o : Option Unit) y => (C i).point y (o.elim (B.space ⊓ rel k) fun _ => B.K v.pt ψ)) (.corner m c) ε u p ∧
      Flat (Y i) (R i * θ) ε u ∧
      ∀ o, (Y i).gauss.Vanishes (.corner m c + ε • std n 1) (-(t * M i) - 2) (p o) := by
  obtain ⟨i₀⟩ := 𝒰.nonempty_of_mem univ_mem
  obtain ⟨σ, a, pa, eq⟩ := (pulls i₀).eq
  obtain ⟨X⟩ : Nonempty (Setup v) := inferInstance
  have pW (k) : 0 < 6 * (a k * (|w| + 1)) := by have := pa k; positivity
  rw [show (6 * n * (|w| + 1)) • Φ 1 = fun k => n * (6 * (a k * (|w| + 1))) from funext fun k => by simp only [Pi.smul_apply, eq, Pi.one_apply, smul_eq_mul]; ring]
  obtain ⟨ε, rfl⟩ : ∃ δ, δ + δ + (δ + δ) + (δ + δ) = ε := ⟨ε / 6, by ring⟩
  replace p : 0 < ε := by linarith
  choose π proj using late.exists_projections
  by_contra bad
  obtain ⟨k, U, count, bad, oρ, splits⟩ := X.exists_splits late proj (not_eventually.1 bad)
  have side (k) {U : Set Site} (u : U.Countable) := X.exists_side 𝒰 C pulls steady M k (c k) (Q := fun x => x.Pos ∧ w < x (σ k)) (pW k) p u fun δ q => by
    have ne : k + 1 ≠ k := by omega
    have z := pa (k + 1)
    have pos : Width.Pos fun j => if j = σ k then |w| + 1 else δ / 6 / a (k + 1) := fun _ => by dsimp; split <;> positivity
    exact ⟨_, ⟨pos, by simp; linarith [le_abs_self w]⟩, pos, by rw [eq]; exact fun j => mul_pos (pa j) (pos _), by simp [eq], by simp only [eq, σ.injective.eq_iff, ne, ite_false]; exact le_of_eq (by field_simp)⟩
  obtain ⟨x, Z, qx, z, d, α, _, f, u, θ, pθ, sum, off, flat, factor⟩ := side 0 count
  obtain ⟨y, Z', qy, z', d', β, _, g, u', θ', pθ', sum', off', flat', factor'⟩ := side 1 (count.union z)
  have key := Splitter.sum pos fun a => .sum pos fun b => splits.mul bounded oρ (factor a).2.some (factor' b).2.some ((factor a).1.mul (factor' b).1)
    (σ.surjective.forall.2 (Fin.forall_fin_two.2 ⟨lt_add_of_lt_of_pos qx.2 (qy.1 _), lt_add_of_pos_of_lt (qx.1 _) qy.2⟩)) qx.1 qy.1 d d' z z'
  rw [← Finset.sum_mul_sum, ← sum, ← sum', ← map_mul] at key
  have le := le_refl (θ ⊔ θ' ⊔ 1)
  simp only [sup_le_iff] at le
  have pR (i) := one_pos.trans_le (one i)
  obtain ⟨t, h⟩ := key.exists_forms (θ := (R · * (θ ⊔ θ' ⊔ 1))) pos (fun i => by simp only [map_add, Cover.Flags.height_single, Cover.Flags.ht, (Y i).gauss_height]; simp [Fibre.height_standard])
    ((flat.and flat').mono fun j h => (h.1.mono (mul_pos (pR _) pθ) (mul_le_mul_of_nonneg_left le.1.1 (pR _).le)).mul (h.2.mono (mul_pos (pR _) pθ') (mul_le_mul_of_nonneg_left le.1.2 (pR _).le))
      (mul_pos (pR _) (by simp))) (fun i => one_le_mul_of_one_le_of_one_le (one i) le.2) (add_pos p p) (oρ none) fun j => (off j).mul ((off' j).mono (by simp))
  obtain ⟨s, h⟩ := (eventually_curry_iff.1 h).exists
  refine bad s ⟨t s, θ ⊔ θ' ⊔ 1, by simp, h.mono fun i ⟨u, q, flat, h, fixes⟩ => ?_⟩
  have range (o) : v.field (π (k s) o).range := range_mem ((proj _).field o)
  have ker (o y) : ((C i).op (1 - ⟨π (k s) o, (proj _).field o⟩) y).ker = (C i).point y (π (k s) o).range := by
    let e : Fn v := ⟨π (k s) o, (proj _).field o⟩
    have idem : (C i).op e y * (C i).op e y = (C i).op e y := congrFun ((map_mul ..).symm.trans (congrArg ((C i).op) (Subtype.ext ((proj (k s)).idem o) : e * e = e))) y
    rw [← (C i).range_op e, map_sub, _root_.map_one]
    exact le_antisymm (fun x m => Lin.Map.mem_image.2 ⟨x, Lin.Sub.mem_top, .symm (by simpa [sub_eq_zero] using m)⟩)
      (Lin.Map.image_le_iff.2 fun x _ => by simpa [sub_eq_zero] using congr($idem x).symm)
  have part (o) : (π (k s) (some o)).range = o.elim (B.space ⊓ rel (k s)) fun _ => B.K v.pt ψ := by
    rw [(proj _).part, Tuple.space, Finset.univ_unique, Finset.inf_singleton]
    exact o.rec rfl fun _ => inf_eq_right.2 (B.K_le ..)
  simp only [ker, (proj _).sum, PHom.map_sup _ (range _) (range _)] at h fixes
  simp only [part] at h fixes
  have deep (o) := (h o).1.mono (E := .corner (fun k => n * (6 * (a k * (|w| + 1)))) c + (ε + ε + (ε + ε) + (ε + ε)) • std n 1) le_rfl
    (by rw [Filling.Divisor.corner, Fin.sum_univ_two]; module)
  exact ⟨u, q, ⟨flat.narrow (mul_pos (pR _) (by simp)), (deep · |>.mem), fun o => (h o).2.trans (by linarith), 
    le_trans (b := ε + ε + (ε + ε)) (by simpa [Finset.sup_univ_eq_iSup, iSup_option] using fixes) (by linarith)⟩, flat, deep⟩

variable (𝒰) (C : ∀ i, Covering v (Y i)) (M : I → ℝ)

def Bounded : Prop := ∀ x, ∀ ε > 0, ∃ t, ∀ᶠ i in 𝒰, ((Y i).gauss.mean fun y => tail (t * M i) (op (C i) x y)) ≤ ε

structure Steady : Prop where
  size : ∃ s, ∀ i, (C i).T.size = s
  act : ∃ f : Matrix.SpecialLinearGroup (Fin n) ℚ_[SteinbergRankThree.Datum.ℓ] → G, Continuous f ∧ ∀ i b, (C i).φ.act (1, b) = f b
  mixes : ∀ γ > 0, ∃ (l : ℕ) (H : Set G), IsCompact H ∧ ∀ i, ∃ g : Fin (l + 1) → (C i).Γ, (Y i).Mixes γ (fun j => (C i).T.move (g j, 1)) ∧ ∀ j, (C i).φ.act (g j, 1) ∈ H

variable {𝒰 M C}

theorem Steady.exists_splitting (steady : Steady C) (pulls : ∀ i, (C i).Pulls Φ) (bounded : Bounded 𝒰 C M) (pos : ∀ i, 0 < M i) {l B ψ rel}
    (late : Late v.toGround w l B ψ rel) (c) (p : 0 < ε) : letI m := (6 * n * (|w| + 1)) • Φ 1
    ∀ᶠ k in l, ∃ t, ∃ θ > 0, ∀ᶠ i in 𝒰, ∃ u p, (Y i).Splitting ((C i).parts B ψ (rel k)) (.corner m c) ε u p ∧ Flat (Y i) θ ε u ∧
      ∀ o, (Y i).gauss.Vanishes (.corner m c + ε • std n 1) (-(t * M i) - 2) (p o) := by
  obtain ⟨⟨s, size⟩, act, mixes⟩ := steady
  obtain ⟨i₀⟩ := 𝒰.nonempty_of_mem univ_mem
  have steady : StretchedReading₂.Steady (fun i => (C i).stretch one_pos) fun _ => 1 := ⟨⟨s, size i₀ ▸ (C i₀).T.size_pos, fun i => ⟨1, by simp, by rw [← size i]⟩⟩, act, fun γ p =>
    let ⟨l, H, c, h⟩ := mixes γ p; ⟨l, H, c, fun i => let ⟨g, a, b⟩ := h i; ⟨g, fun _ => a _, b⟩⟩⟩
  refine (steady.exists_splitting (Φ := Φ) (by simp) (fun i => .mk _ _ (by simpa using pulls i)) bounded pos late c p).mono fun k ⟨t, θ, p, h⟩ =>
    ⟨t, θ, p, h.mono fun i ⟨u, q, h, flat, deep⟩ => ?_⟩
  have mem := late.within.mem ()
  have const := Class.inf _ (v.const_space mem) (late.const k)
  have part (o : Option Unit) (y) : point (C i) y (o.elim (B.space ⊓ rel k) fun _ => B.K v.pt ψ) = (C i).parts B ψ (rel k) o y := by
    change (C i).φ.emb y (onField _ _) = _
    cases o
    · erw [onField_const _ const]; exact (C i).φ.emb_const y ((C i).hom.const const)
    · erw [onField_K _ mem]; exact (C i).φ.emb_K ((C i).φ.generic y) ((C i).hom.mem mem) _
  replace flat : Flat (Y i) θ ε u := ⟨by simpa using ((Y i).gauss.integral_stretch one_pos).1 flat.1, by simpa using show _ ≤ (Y i).gauss.depth ((1 : ℝ) • ε • std n 1) (1 * θ) u from flat.2⟩
  replace deep (o) := ((Y i).gauss.vanishes_stretch one_pos).1 (deep o)
  simp only [one_smul, part] at deep h
  exact ⟨u, q, ⟨flat.narrow p, (deep · |>.mem), h.into, h.fixes⟩, flat, deep⟩

end SteinbergForms.Canonical.Map
