import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.TermLattice
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.Defs
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.CornerTerms

noncomputable section

namespace SteinbergForms.Tame

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Cover Cover.Frac
open ValuedField hiding Lies Basis
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Cover.Rational (total)
open Finset (univ)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]
  {I J Γ P : Type} [Fintype I] [Fintype J] [Group Γ] {G : DimGroup} [MulAction G P] {X : Variety K G P} {T : Y.Toric Γ} {var : X.Var} {φ : Mapped T var}
  {s t c e η p : ℝ} {x : Frac Y 𝒰} {g : SL(n, ℚ_[ℓ])} {𝔑 𝔐 : Finset (Frac Y 𝒰 × Frac Y 𝒰)}

omit [n.AtLeastTwo] in
theorem _root_.SteinbergForms.Cover.InSpan.comb (h : InSpan s p 𝔑 x) {θ : J → _} (onto : ∀ β ∈ 𝔑, ∃ j, θ j = β) : Comb s θ (fun _ => p) x := fun E q l => by
  classical
  obtain ⟨b, m, rfl⟩ := h E q l
  refine Finset.sum_induction _ (fun x => ∃ b : J → _, (∀ j, b j ∈ S Y 𝒰 E ∧ Above p (b j)) ∧ x = ∑ j, (θ j).1 * (θ j).2 * b j) ?_ ⟨0, by simp [Above.zero]⟩ fun β k => ?_
  · rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩
    exact ⟨a + b, fun j => ⟨add_mem (h j).1 (k j).1, (h j).2.add (k j).2⟩, by simp [mul_add, Finset.sum_add_distrib]⟩
  · obtain ⟨j, rfl⟩ := onto β k
    exact ⟨Pi.single j (b (θ j)), fun i => by by_cases e : i = j <;> simp [e, m, Above.zero], by simp [Pi.single_apply]⟩

theorem smul_rational (π : Laurent.Sym) : x ∈ φ.rational 𝒰 → π • x ∈ φ.rational 𝒰 := fun ⟨f, e⟩ =>
  ⟨⟨π • f.1, show var.field.upow 𝒰 (π • f.1).graph from Op.graph_smul (x := f.1) π ▸ SubField.perm_mem _ π f.2⟩, e ▸ φ.dominant.pull_smul π f.2⟩

omit [n.AtLeastTwo] in
theorem count_of_move (h : Above p (Frac.move T (fun _ => (1, g)) x)) (t) (l : t < p) : count (fun _ => T.vertex g⁻¹ 0) (fun _ => t) x ≤ 0 := by
  obtain ⟨s, a, b⟩ := exists_between l
  refine le_trans ?_ (h s b)
  simpa [← mul_move, Pi.mul_def, ← Prod.one_eq_mk, ← Pi.one_def, T.vertex_zero, meanGaussValuationCount] using
    count_move T (fun _ => (1, g⁻¹)) (fun _ => 1) (fun _ => 0) (Frac.move T (fun _ => (1, g)) x) fun _ : ℕ => a

theorem smul_pure {q β} (h : φ.IsPure (𝒰 := 𝒰) q g p β) (π : Laurent.Sym) : φ.IsPure (π • q) g p (π • β) :=
  have ⟨m, u, a, b, c, d, e, f⟩ := h.split
  ⟨smul_rational π h.1, smul_S π h.2, π • m, π • u, smul_S π a, by simp [← smul_mul', b], by simp [← smul_mul', c], d.smul π, e.smul π, by rw [Frac.move_smul]; exact f.smul π⟩

namespace Kernels

def Transfers (𝒦 : Kernels Y) (v : Y.Vertex) (t c e : ℝ) : Prop := ∀ (J : Type) [Fintype J], ∃ γ > 0, ∀ᶠ ψ in 𝒦.thin, ∀ {a a' : J → Y.Pt → Bop K} {B₁ B₂},
  Rational.Narrow v Y.gauss γ a a' → (∀ j, B₁ j ≲ Λ Y t) → (∀ j, B₂ j ≲ Λ Y t) →
    (Y.gauss.mean fun y => gens (twist c (total a' B₁ y)) (total a' B₂ y ⊔ sub (𝒦.Z y ψ t))) ≤
      (v.mean fun y => gens (total a B₁ y) (total a B₂ y ⊔ sub (𝒦.Z y ψ t))) + e * 𝒦.ν ψ

namespace Stage

variable {𝒦 : Kernels Y} {σ : 𝒦.Stage 𝒰 t} {v : Y.Vertex}

theorem transfer [v.Good] (h : 𝒦.Transfers v t c e) {u : I ⊕ J → Frac Y 𝒰} {r r' : I ⊕ J → _} {B : I ⊕ J → σ.Fam} (m : ∀ j, u j ∈ S Y 𝒰 0)
    (o : ∀ j, Lies Y.sitesᶜ (u j)) (hr : ∀ j, Rep v (u j) (r j)) (hr' : ∀ j, Rep Y.gauss (u j) (r' j)) (b : ∀ j, Bounded (B j))
    (const : ∀ j p y z, B j p y = B j p z)
    (l : IsNearlyContainedFamily v 0 (univ.sup fun j => sm (r (.inr j)) (B (.inr j))) (univ.sup fun j => sm (r (.inl j)) (B (.inl j)))) :
    IsNearlyContainedFamily Y.gauss e (tw c (univ.sup fun j => sm (r' (.inr j)) (B (.inr j)))) (univ.sup fun j => sm (r' (.inl j)) (B (.inl j))) := by
  choose a U ha cU dU oa using fun j => exists_deep v (exists_count v (u j)).choose_spec Y.countable le_rfl (o j)
  choose a' U' ha' cU' dU' oa' using fun j => exists_deep _ (exists_count Y.gauss (u j)).choose_spec Y.countable le_rfl (o j)
  obtain ⟨y⟩ := v.mean.nonempty
  obtain ⟨M, const⟩ : ∃ M : _ → _ → _, ∀ j p y, B j p y = M j p := ⟨_, fun j p z => const j p z y⟩
  replace l := (IsNearlyContainedFamily.sups fun j _ => (ha (.inr j)).le (hr _) (b _)).left (l.right (.sups fun j _ => (hr (.inl j)).le (ha _) (b _)))
  refine ((IsNearlyContainedFamily.sups fun j _ => (hr' (.inr j)).le (ha' _) (b _)).tw c).left (.right ?_ (.sups fun j _ => (ha' (.inl j)).le (hr' _) (b _)))
  refine .of_gap ((Bounded.sup (fun _ => (b _).sm (ha' _).1) _).tw c) fun ε pε S => ?_
  obtain ⟨γ, pγ, h⟩ := h (Option (I ⊕ J))
  obtain ⟨k, f, unit, on, hf⟩ := exists_unital m Y.countable (lies_pi.2 o)
  obtain ⟨W, dW, cW, on⟩ := on.exists_countable
  replace on := lies_prod.1 (on.mono (Set.subset_union_left (t := ⋃ j, U j ∪ U' j)))
  have near {v} {a : I ⊕ J → _} (h : ∀ j, Rep v (u j) (a j)) :
      ∀ᶠ i in 𝒰, ∀ j, v.rank (Option.elim' 1 (a · i) j * (k i).1 - Option.elim' (k i).1 (fun j => (f j i).1) j) ≤ γ :=
    eventually_all.2 <| Option.forall.2 ⟨by simp [Frames.List.rank, pγ.le], fun j => rank_le v (r := a j * fun i => (k i).1) (r' := fun i => (f j i).1)
      (by simpa [(h j).eq, Rand.of_apply] using congrArg (Frac.on fun _ => v) (hf j).2) pγ⟩
  have narrow : ∀ᶠ i in 𝒰, Nonempty (Rational.Narrow v Y.gauss γ (Option.elim' 1 (a · i)) (Option.elim' 1 (a' · i))) := by
    filter_upwards [near ha, near ha', unit γ pγ, eventually_all.2 fun j => (hf j).1 γ pγ] with i n n' u m
    have ok := on_of_lies (on.1.apply i)
    exact ⟨_, _, _, cW.union (Set.countable_iUnion fun j => (cU j).union (cU' j)), by simp [dU, dU', Set.subset_compl_iff_disjoint_left.1 dW], ok,
      Option.forall.2 ⟨ok, fun j => on_of_lies ((on.2.apply j).apply i)⟩,
      Option.forall.2 ⟨fun _ => .one, fun j y => (oa j i y).1.mono fun _ m => .inr (Set.mem_iUnion.2 ⟨j, .inl m⟩)⟩,
      Option.forall.2 ⟨fun _ => .one, fun j y => (oa' j i y).1.mono fun _ m => .inr (Set.mem_iUnion.2 ⟨j, .inr m⟩)⟩,
      u.1.mem, Option.forall.2 ⟨u.1.mem, by simpa only [zero_add] using! m⟩, u.le.trans (by simpa using Y.gauss.length_le zero_le_one _), n, n'⟩
  filter_upwards [σ.indices fun _ _ => narrow, σ.cells h, eventually_all.2 b,
    l.gap_le (.sup (fun _ => (b _).sm (ha _).1) _) (.sup (fun _ => (b _).sm (ha _).1) _) pε S] with p ⟨N⟩ h b l
  replace b (j) := const j p y ▸ b j y
  replace h := h (B₁ := Option.elim' ⊥ (Sum.elim ⊥ fun j => twist ε (M (.inr j) p))) (B₂ := Option.elim' (twist (S (σ.i p)) (Λ Y t)) (Sum.elim (fun j => M (.inl j) p) ⊥)) N
    (by simp [Option.forall, b]) (by simp [Option.forall, b])
  have sup (F : Option (I ⊕ J) → K.Mod (Fin (Y.dim (wt n t)))) :
      univ.sup F = (univ.sup fun j => F (some (.inl j))) ⊔ (univ.sup fun j => F (some (.inr j))) ⊔ F none :=
    eq_of_forall_ge_iff fun _ => by simp [Option.forall, and_comm]
  simp [total, sup, gap, deep, const, sup_assoc, twist_comm ε, -twist_twist] at h l ⊢
  linarith

theorem pure {q β} (h : φ.IsPure (𝒰 := 𝒰) q g p β) (oq : Lies Y.sitesᶜ q) (o : Lies Y.sitesᶜ β) :
    ∃ V, ∃ u ∈ S Y 𝒰 0, Lies Y.sitesᶜ u ∧ ∀ (v : Y.Vertex) [v.Good] (c), v = Y.gauss ∧ c = 0 ∨ v = T.vertex g⁻¹ 0 ∧ c = p → ∀ a, Rep v q a →
      ∃ r r', Term v (φ.rational 𝒰) β r V ∧ Rep v u r' ∧
        IsNearlyContainedFamily v 0 (sm a (sm r (σ.lattice V))) (tw c (sm r' (σ.lattice V))) ∧ IsNearlyContainedFamily v 0 (tw c (sm r' (σ.lattice V))) (sm a (sm r (σ.lattice V))) := by
  obtain ⟨m, u, hu, e, inv, d, gauss, val⟩ := h.split
  obtain ⟨o₁, o₂⟩ := lies_prod.1 o
  have unit : IsUnit β.2 := Frac.isUnit_iff_norm.2 (by simpa [inv] using Frac.norm_mul_le_right u β.2)
  have ou : Lies Y.sitesᶜ u := (unit.mul_right_cancel ((inv_mul unit).trans inv.symm) :) ▸ lies_inv o₂
  have om : Lies Y.sitesᶜ m := (lies_prod.2 ⟨oq, o⟩).of fun π f => by
    rw [show m = q * β.1 * β.2 by rw [e, mul_assoc, inv, mul_one], smul_mul', smul_mul']; exact congr($f.1 * $f.2.1 * $f.2.2)
  obtain ⟨W, cW, on, om'⟩ := d.symm.exists_countable
  rw [lies_prod] at on
  obtain ⟨V, b, oV⟩ := exists_basis h.narrow cW on.2 o₂
  refine ⟨V, u, hu, ou, fun v _ c k a ha => ?_⟩
  obtain ⟨⟨r, hr⟩, r', hr'⟩ := And.intro (exists_rep v o₁) (exists_rep v ou)
  refine ⟨r, r', ⟨h.rational, o₁, hr, b⟩, hr', ?_⟩
  rw [familySmul_familySmul]
  refine scalars b om ou ⟨W, om', lies_prod.2 ⟨on.1, oV⟩⟩ gauss.unit ?_ ?_ (e ▸ ha.mul hr) hr' <;> obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := k
  exacts [gauss.above, count_of_move val.above, gauss.above_inv, count_of_move (by rw [map_inv_of _ gauss.unit]; exact val.above_inv)]

theorem corner (C : φ.Corner g η s 𝔑 𝔐) (rows : ∀ b, 𝒦.Rows (T.vertex b 0) (φ.rational 𝒰 : Set (Frac Y 𝒰))) (abs : σ.Absorbs Y.gauss) (abs' : σ.Absorbs (T.vertex g⁻¹ 0))
    (tr : 𝒦.Transfers (T.vertex g⁻¹ 0) t c e) (lt : c < η) (pos : 0 ≤ s) (small : n * s ≤ t / 8) {θ θ' r r' V V' : J → _}
    (onto : ∀ β ∈ 𝔑, ∃ j, θ j = β) (mem : ∀ j, θ' j ∈ 𝔐) (τ : Laurent.Sym) (o : Lies Y.sitesᶜ (τ • (θ, θ')))
    (h : ∀ j, Term Y.gauss (φ.rational 𝒰) (τ • θ j) (r j) (V j)) (h' : ∀ j, Term Y.gauss (φ.rational 𝒰) (τ • θ' j) (r' j) (V' j)) :
    IsNearlyContainedFamily Y.gauss e (tw c (univ.sup fun j => sm (r' j) (σ.lattice (V' j)))) (univ.sup fun j => sm (r j) (σ.lattice (V j))) := by
  have row : 𝒦.Rows Y.gauss (φ.rational 𝒰 : Set (Frac Y 𝒰)) := T.vertex_zero ▸ rows 1
  let β : C.first ⊕ C.second → _ := Sum.elim Subtype.val Subtype.val
  obtain ⟨π, fix, o⟩ := o.exists_copy Y.countable (Nominal.lies (τ • (C.q, β)))
  rw [← mul_smul] at fix o
  generalize π * τ = π at fix o
  simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff, Pi.smul_apply, lies_prod, lies_pi] at fix o
  simp only [← fix.1, ← fix.2] at h h'
  choose ρ nonneg first low using fun j : C.first => C.pure_first j j.2
  have : ∀ j, φ.IsPure C.q g (Sum.elim ρ 0 j) (β j) := Sum.forall.2 ⟨first, fun j => C.pure_second j j.2⟩
  choose U u hu ou k using fun j => pure (σ := σ) (smul_pure (this j) π) o.1 (o.2 j)
  obtain ⟨⟨q, hq⟩, q', hq'⟩ := And.intro (exists_rep Y.gauss o.1) (exists_rep (T.vertex g⁻¹ 0) o.1)
  choose F a term ha down up using fun j => k j _ _ (.inl ⟨rfl, rfl⟩) q hq
  choose F' a' term' ha' down' up' using fun j => k j _ _ (.inr ⟨rfl, rfl⟩) q' hq'
  have comb {𝔉 : Finset _} {x p} (h : InSpan (Y := Y) (𝒰 := 𝒰) s p 𝔉 x) := (h.comb (J := 𝔉) (θ := Subtype.val) fun β m => ⟨⟨β, m⟩, rfl⟩).smul π
  let M (j) := sm (F j) (σ.lattice (U j))
  have bd (j) : Bounded (M j) := (σ.bounded (term j).basis).sm (term j).rep.1
  have h₁ := (IsNearlyContainedFamily.sup (s := univ) fun (j : C.second) _ =>
    span (rows g⁻¹) abs' pos small (term' (.inr j)) (term' <| .inl ·) (by simpa using! comb (C.second_le j j.2))).sm hq'.1
  simp only [map_finset_sup, tw_zero, Function.comp_def] at h₁
  have h₂ := transfer (B := fun j => tw (Sum.elim ρ 0 j) (σ.lattice (U j))) tr hu ou ha' ha (fun j => (σ.bounded (term j).basis).tw _) (fun _ _ _ _ => rfl)
    (by simpa only [familySmul_twist] using (IsNearlyContainedFamily.sups fun j _ => up' (.inr j)).left (h₁.right (.sups fun j _ => down' (.inl j))))
  have h₃ : IsNearlyContainedFamily Y.gauss e (tw c (univ.sup (M <| .inr ·))) (univ.sup fun j => tw (ρ j) (M (.inl j))) := by
    refine .cancel ?_ hq ((isUnit_perm π).2 C.unit) o.1 ((Bounded.sup (fun _ => bd _) _).tw c) (.sup (fun _ => (bd _).tw _) _)
    rw [familySmul_twist, map_finset_sup (sm q), map_finset_sup (sm q)]
    exact ((IsNearlyContainedFamily.sups fun j _ => by simpa [M] using down (.inr j)).tw c).left (h₂.right (.sups fun j _ => by simpa [M] using (up (.inl j)).tw (ρ j)))
  have h₄ : IsNearlyContainedFamily Y.gauss 0 (univ.sup (M <| .inl ·)) (univ.sup (M <| .inr ·)) := .sup fun j _ => by
    simpa only [tw_zero] using span (q := fun _ => 0) row abs pos small (term (.inl j)) (term <| .inr ·) (by simpa using! comb (C.first_le j j.2))
  have h₅ : IsNearlyContainedFamily Y.gauss 0 (univ.sup fun j => sm (r' j) (σ.lattice (V' j))) (univ.sup (M <| .inl ·)) := .sup fun j _ => by
    simpa only [tw_zero] using span (q := fun _ => 0) row abs pos small (h' j) (term <| .inl ·) (by simpa using! comb (C.le_first _ (mem j)))
  refine (h₅.tw c).left (.nakayama ((h₄.tw c).left (h₃.right (.sup fun j _ => ?_))) ((Bounded.sup (fun _ => bd _) _).tw c) (sub_pos.2 lt))
  rw [tw_tw, sub_add_cancel, map_finset_sup]
  obtain l | l := le_or_gt η (ρ j)
  · exact (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ j) fun _ _ => twist_le_twist l le_rfl)).near
  obtain ⟨x, a, b⟩ := low j l
  refine .left (A := M (.inl j)) (LE.le.near fun _ _ => twist_le _ (nonneg j)) ?_
  refine (span (R := Sum.elim r (F <| .inl ·)) (U := Sum.elim V (U <| .inl ·)) row abs pos small (term (.inl j)) (Sum.forall.2 ⟨h, (term <| .inl ·)⟩)
    (((a.comb onto).smul π).add (θ' := π • Subtype.val) (q' := fun _ : C.first => η) (by simpa [smul_sub] using! comb (b η)))).right (LE.le.near ?_)
  exact Finset.sup_le (Sum.forall.2 ⟨fun i _ => le_sup_of_le_left (Finset.le_sup_of_le (Finset.mem_univ i) tw_zero.le),
    fun i _ => le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ i) le_rfl)⟩)

end Stage

end Kernels

end SteinbergForms.Tame
