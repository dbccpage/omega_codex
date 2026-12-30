import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.IntegralModelSections
import Gln.GaussianModel.SteinbergForms.Theta.Torus.PolarisationClasses

noncomputable section
namespace SteinbergForms.Local.LocalThetaSections
open MvPowerSeries Abelian Filter Topology Maass SteinbergRankThree.Half
open SteinbergRankThree.Datum (ℓ)
open Fintype (card)
open Theta (Classes Monomials)
open scoped ComplexOrder Pointwise
set_option linter.unusedSectionVars false

variable [SteinbergRankThree.Datum] {V ι κ J : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] {A : Torus V ι} [A.Algebraic] {num : Qbar →+* Cl} {E : Curve}
  {Λ : Submodule ℤ V} [Λ.IsLattice ℚ] {Q : Matrix ι κ ℂ_[ℓ]} (Z : Atlas A num E Λ Q) (σ : Scale) (L : Matrix ι ι ℂ)

structure System where
  dim : σ → ℕ
  cls : σ → Matrix ι ι ℂ
  sec (i) : Fin (dim i) → V → MvPowerSeries ι Qbar
  posDef : L.PosDef
  classes : Classes A Λ L cls
  tendsto_dim : Tendsto (fun i => (dim i / σ.N i ^ card ι : ℝ)) σ.𝒰 (𝓝 (A.vol Λ L))
  monomials : Monomials A Λ cls sec
  whole (i u) : Whole A num Λ (cls i) (sec i u)
  rat (a) : ∃ 𝕜, ∀ i u, Z.ser (cls i) a (sec i u) ∈ rational κ 𝕜
  orth (i) : Orth fun u => Z.fn (cls i) 0 (sec i u)

omit [SteinbergRankThree.Datum] in
theorem forall_unit {P : (Unit →₀ ℕ) → Prop} : (∀ d, P d) ↔ ∀ d, P (.single () d) := ⟨fun h _ => h _, fun h d => Finsupp.unique_single d ▸ h _⟩

def IsMono (s : Set (Matrix ι ι ℂ × (V → MvPowerSeries ι Qbar))) (n : ℕ) (H : Matrix ι ι ℂ) (F : V → MvPowerSeries ι Qbar) : Prop :=
  ∃ m : Multiset _, m ≠ 0 ∧ (∀ x ∈ m, x ∈ s) ∧ m.card ≤ n ∧ (m.map Prod.fst).sum = H ∧ (m.map Prod.snd).prod = F

theorem Atlas.exists_span {r} {G : Fin r → Matrix ι ι ℂ} (g : ∀ j, A.Ample Λ (G j)) : ∃ s : Set _, s.Finite ∧ (∀ x ∈ s, Whole A num Λ x.1 x.2) ∧ ∀ k : Fin r → ℕ, k ≠ 0 →
    A.Ample Λ (∑ j, k j • G j) ∧ Z.X.Θ (∑ j, k j • G j) ≤ .span _ {f ∈ Z.X.Θ (∑ j, k j • G j) |
      ∃ F, Whole A num Λ (∑ j, k j • G j) F ∧ Z.X.Rel (∑ j, k j • G j) f F ∧ IsMono s (∑ j, k j) (∑ j, k j • G j) F} := by
  classical
  have amp {k : Fin r → ℕ} (z : k ≠ 0) : A.Ample Λ (∑ j, k j • G j) := by
    obtain ⟨j, z⟩ := Function.ne_iff.1 z
    rw [← Finset.sum_filter_of_ne (p := fun j => k j ≠ 0) fun _ _ => left_ne_zero_of_smul]
    exact Finset.sum_induction_nonempty _ _ (fun _ _ => .add) ⟨j, by simpa⟩ fun j m => (g j).nsmul (Nat.pos_of_ne_zero (by simpa using m))
  obtain ⟨c, le⟩ := Z.X.le_mul G g
  have (k : Fin r → ℕ) (z : k ≠ 0) : (Z.X.Θ (∑ j, k j • G j)).FG := let ⟨_, b, _⟩ := Z.X.exists_basis (amp z); Module.Finite.iff_fg.1 (.of_basis b)
  choose! t span using this
  choose! F w rel using fun H h f => Z.exists_whole (H := H) h (f := f)
  have mem {k f} (z) (m : f ∈ t k) := (span k z).le (Submodule.subset_span m)
  refine ⟨⋃ k ∈ Set.Iic (fun _ => c + 1) \ {0}, (fun f => (∑ j, k j • G j, F (∑ j, k j • G j) f)) '' t k, ?_, ?_, fun k z => ⟨amp z, ?_⟩⟩
  · exact (Set.finite_Iic _).sdiff.biUnion fun k _ => (t k).finite_toSet.image _
  · simp only [Set.mem_iUnion₂]; rintro _ ⟨k, z, f, m, rfl⟩; exact w _ (amp z.2) _ (mem z.2 m)
  induction k using WellFoundedLT.induction with | _ k ih =>
  by_cases l : k ≤ fun _ => c + 1
  · exact (span k z).ge.trans (Submodule.span_mono fun f m => ⟨mem z m, _, w _ (amp z) _ (mem z m), rel _ (amp z) _ (mem z m), {(∑ j, k j • G j, F (∑ j, k j • G j) f)}, by simp,
      fun x o => Set.mem_biUnion (x := k) ⟨l, z⟩ ⟨f, m, (Multiset.mem_singleton.1 o).symm⟩, Nat.pos_of_ne_zero (by simpa [funext_iff] using z), by simp⟩)
  obtain ⟨j, l⟩ := not_forall.1 l
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 (show Pi.single j 1 ≤ k from fun i => by by_cases e : i = j <;> simp [e]; simp at l; omega)
  replace l : c < k j := by simpa using l
  have y : k ≠ 0 := fun e => by simp [e] at l
  have u := ih k (lt_add_of_pos_right _ (by simp)) y
  have v := ih (Pi.single j 1) (lt_add_of_pos_left _ (pos_of_ne_zero y)) (by simp)
  have e : ∑ i, (Pi.single j 1 : Fin r → ℕ) i • G i = G j := by simp [Pi.single_apply]
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, e] at v ⊢
  refine (le k j l.le).trans ((mul_le_mul' u v).trans ((Submodule.span_mul_span ..).trans_le (Submodule.span_mono ?_)))
  rintro _ ⟨f, ⟨a, F, b, c, m, n, o, l, p, q⟩, f', ⟨a', F', b', c', m', -, o', l', p', q'⟩, rfl⟩
  refine ⟨Z.X.mul_mem b.ample b'.ample a a', _, b.mul b', fun a t => ?_, m + m', by simp [n], fun x i => (Multiset.mem_add.1 i).elim (o x) (o' x),
    by simpa using add_le_add l l', by simp [p, p', q, q']⟩
  simp only [Pi.mul_apply, map_mul, c a t, c' a t, Z.X.triv_add b.ample b'.ample]; ring

variable {σ L} in
theorem exists_pieces {H : σ → _} (c : Classes A Λ L H) (p : L.PosDef) : ∃ S : Set (Matrix ι ι ℂ), S.Finite ∧ (∀ X ∈ S, A.Ample Λ X) ∧
    ∀ᶠ i in σ.𝒰, ∃ n < σ.N i, ∃ X : ℕ → Matrix ι ι ℂ, (∀ k, X k ∈ S) ∧ ∑ k ∈ .range (n + 2), X k = H i :=
  (Classes.exists_pieces (A := A) (Λ := Λ) σ p).imp fun _ ⟨f, a, h⟩ => ⟨f, fun _ m => by simpa using a _ m _ m _ m,
    (h (H := H) one_pos (by rwa [one_smul])).mono fun _ => .imp fun _ => .imp_left fun l => by rw [one_mul] at l; exact_mod_cast l⟩

variable {L} in
theorem nonempty_system (p : L.PosDef) (real : L ∈ Submodule.span ℝ {H | A.Rational H}) : Nonempty (System Z σ L) := by
  obtain ⟨H, c⟩ := Theta.exists_classes A Λ σ real
  obtain ⟨S, f, amp, ev⟩ := exists_pieces c p
  obtain ⟨r, G, rfl⟩ := f.fin_embedding
  obtain ⟨s, fin, w, span⟩ := Z.exists_span (G := G) fun j => amp _ ⟨j, rfl⟩
  let good (i) := ∃ k : Fin r → ℕ, k ≠ 0 ∧ ∑ j, k j ≤ 2 * σ.N i ∧ ∑ j, k j • G j = H i
  replace ev : ∀ᶠ i in σ.𝒰, good i := ev.mono fun i ⟨n, l, X, m, e⟩ => by
    choose j x using m
    have : ∑ t, (∑ k ∈ .range (n + 2), Pi.single (j k) 1 : Fin r → ℕ) t = n + 2 := by simp only [Finset.sum_apply]; rw [Finset.sum_comm]; simp
    refine ⟨_, fun z => by rw [z] at this; simp at this, this.trans_le (by omega), .trans ?_ e⟩
    simp only [Finset.sum_apply, Finset.sum_smul]; rw [Finset.sum_comm]; simp [Pi.single_apply, x]
  have (i : σ) : ∃ (n : ℕ) (F : Fin n → _), (∀ u, Whole A num Λ (H i) (F u) ∧ IsMono s (2 * σ.N i) (H i) (F u)) ∧ (Orth fun u => Z.fn (H i) 0 (F u)) ∧ (good i → n = A.vol Λ (H i)) := by
    obtain ⟨k, z, l, e⟩ | z := em (good i)
    swap; · exact ⟨0, 0, fun u => u.elim0, fun _ _ _ u => u.elim0, z.elim⟩
    obtain ⟨a, le⟩ := e ▸ span k z
    obtain ⟨n, b, -, v, -⟩ := Z.X.exists_basis a
    have := Module.Finite.of_basis b; have := Module.Free.of_basis b
    have := Module.finitePresentation_of_projective (placeOf num Z.K).ring (Z.X.Θ (H i))
    have := Module.Flat.of_free (R := (placeOf num Z.K).ring) (M := Z.X.Θ (H i))
    obtain ⟨μ, f, b', e⟩ := Module.exists_basis_of_span_of_flat (R := (placeOf num Z.K).ring)
      (Subtype.val : {f : Z.X.Θ (H i) // ∃ F, Whole A num Λ (H i) F ∧ Z.X.Rel (H i) f F ∧ IsMono s (∑ j, k j) (H i) F} → _) <| top_unique <| by
      rw [← Submodule.map_le_map_iff_of_injective (Submodule.injective_subtype _), Submodule.map_subtype_top, Submodule.map_span]
      exact le.trans (Submodule.span_mono fun f m => ⟨_, ⟨⟨⟨f, m.1⟩, m.2⟩, rfl⟩, rfl⟩)
    choose F w r m using fun u => (f (b.indexEquiv b' u)).2
    exact ⟨n, F, fun u => ⟨w u, (m u).imp fun _ ⟨a, b, c, d⟩ => ⟨a, b, c.trans l, d⟩⟩, Z.orth a (b'.reindex (b.indexEquiv b').symm) (by simpa [e] using r), fun _ => v⟩
  choose n F m o v using this
  refine ⟨n, H, F, p, c, (Theta.tendsto_vol c.tendsto).congr' (ev.mono fun i g => congrArg (· / _) (v i g).symm),
    ⟨s, 2, fin, fun x o => ⟨(w x o).ample, (w x o).mem⟩, .of_forall fun i u => (m i u).2.imp fun _ ⟨_, b, c, d⟩ => ⟨b, mod_cast c, d⟩⟩, fun i u => (m i u).1, fun a => ?_, o⟩
  refine (fin.eventually_all.2 fun x o => Z.ser_rat (w x o).ample (w x o).mem a).exists.imp fun 𝕜 k i u => ?_
  obtain ⟨t, z, o, -, e, f⟩ := (m i u).2
  rw [← e, ← f]; clear e f
  refine And.right (a := A.Ample Λ (t.map Prod.fst).sum) ?_
  induction t using Multiset.induction with
  | empty => exact (z rfl).elim
  | cons x t ih =>
    rw [Multiset.forall_mem_cons] at o
    obtain ⟨o, o'⟩ := o
    obtain rfl | z := eq_or_ne t 0
    · simpa using ⟨(w x o).ample, k x o⟩
    obtain ⟨a, b⟩ := ih z o'
    simpa [Z.ser_mul (w x o).ample a] using ⟨(w x o).ample.add a, mul_mem (k x o) b⟩

variable {σ L}

include Z in
theorem Atlas.exists_units [Finite J] {H : σ → _} (c : Classes A Λ L H) (p : L.PosDef) {a : J → V} (t : ∀ j, Λ.mkQ (a j) ∈ tame Λ ℓ) :
    ∃ F : σ → _, Monomials A Λ H (fun i (_ : Unit) => F i) ∧ ∀ᶠ i in σ.𝒰, Whole A num Λ (H i) (F i) ∧ ∀ j, ‖toP num (constantCoeff (F i (a j)))‖ = 1 := by
  obtain ⟨S, f, amp, ev⟩ := exists_pieces c p
  choose! F w u using fun X (m : X ∈ S) => Z.exists_unit (H := X) (amp _ m) t
  obtain ⟨n, ev⟩ := ev.choice
  obtain ⟨X, e⟩ := (ev.mono fun _ => And.right).choice
  refine ⟨fun i => ∏ k ∈ .range (n i + 2), F (X i k), ⟨_, 2, f.image fun X => (X, F X), Set.forall_mem_image.2 fun X m => ⟨(w X m).ample, (w X m).mem⟩, ?_⟩,
    e.mono fun i e => ⟨e.2 ▸ ?_, fun j => by simp [u _ (e.1 _)]⟩⟩
  · filter_upwards [ev, e] with i l e _
    exact ⟨(Multiset.range (n i + 2)).map fun k => (X i k, F (X i k)), Multiset.forall_mem_map_iff.2 fun k _ => ⟨_, e.1 k, rfl⟩,
      by rw [Multiset.card_map, Multiset.card_range]; norm_cast; omega, by rw [Multiset.map_map]; exact e.2, by rw [Multiset.map_map]; rfl⟩
  refine Nat.rec (motive := fun n => Whole A num Λ (∑ k ∈ .range (n + 1), X i k) (∏ k ∈ .range (n + 1), F (X i k))) (by simpa using w _ (e.1 0)) (fun n h => ?_) _
  rw [Finset.sum_range_succ, Finset.prod_range_succ]; exact h.mul (w _ (e.1 _))

variable (num) in
theorem rational_monomials {μ : σ → Type} {H} {F : ∀ i, μ i → _} (h : Monomials A Λ H F) (a) : ∀ᶠ 𝕜 in atTop, ∀ᶠ i in σ.𝒰, ∀ u, (F i u a).map (toP num) ∈ rational ι 𝕜 := by
  obtain ⟨s, C, f, g, m⟩ := h
  refine (f.eventually_all.2 fun x o => eventually_rational num (Torus.overNumberField (g x o).1 (g x o).2 a)).mono fun 𝕜 k => m.mono fun i m u => ?_
  obtain ⟨t, o, -, -, e⟩ := m u
  exact e ▸ ((rational ι 𝕜).comap ((MvPowerSeries.map (toP num)).comp (Pi.evalRingHom (fun _ => MvPowerSeries ι Qbar) a))).multiset_prod_mem _
    (Multiset.forall_mem_map_iff.2 fun x i => k x (o x i))

namespace System
variable {Z} (S : System Z σ L) {a : V}

abbrev fn (a : V) (i : σ) (u : Fin (S.dim i)) : Pt κ → ℂ_[ℓ] := Z.fn (S.cls i) a (S.sec i u)

theorem rational (t : Λ.mkQ a ∈ tame Λ ℓ) : E.Rational (S.fn a) := (S.rat a).imp fun _ h i u => ⟨_, ⟨Z.ser_int (S.whole i u) t, h i u⟩, rfl⟩

theorem dim_bounds : ∃ C > (0 : ℝ), ∀ᶠ i in σ.𝒰, (σ.N i : ℝ) ^ card ι ≤ C * S.dim i ∧ S.dim i ≤ C * σ.N i ^ card ι := by
  have p := A.vol_pos (Λ := Λ) S.posDef
  obtain ⟨C, l⟩ := exists_gt (max (A.vol Λ L) (A.vol Λ L)⁻¹)
  obtain ⟨a, b⟩ := max_lt_iff.1 l
  refine ⟨C, p.trans a, ?_⟩
  filter_upwards [S.tendsto_dim.eventually_le_const a, S.tendsto_dim.eventually_const_le (inv_lt_of_inv_lt₀ p b)] with i u v
  have n : (0 : ℝ) < σ.N i ^ card ι := pow_pos (mod_cast σ.N_pos i) _
  exact ⟨(inv_mul_le_iff₀ (p.trans a)).1 ((le_div_iff₀ n).1 v), (div_le_iff₀ n).1 u⟩

instance : SteinbergRankThree.HasChart fun i => Fin (S.dim i) := by
  obtain ⟨C, -, h⟩ := S.dim_bounds
  refine ⟨((Scale.Poly.const ⌈C⌉₊).mul (Scale.Poly.N.pow (card ι))).mono (h.mono fun i h => ?_), h.mono fun i h => ⟨0, Nat.pos_of_ne_zero fun z => ?_⟩⟩
  · rw [Fintype.card_fin]; exact_mod_cast h.2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
  · exact (pow_pos (Nat.cast_pos.2 (σ.N_pos i)) _).not_ge (h.1.trans (by simp [z]))

theorem indep (i) : LinearIndependent Qbar (S.sec i) := Fintype.linearIndependent_iff.2 fun c e u => by
  refine (map_eq_zero num).1 (norm_le_zero_iff.1 (S.orth i (num <| c ·) 0 (fun x => ?_) u))
  rw [← E.fn_comb fun u => Z.ser_int (S.whole i u) (zero_mem _)]
  erw [← Z.ser_sum c, e]
  simp [Atlas.ser, Curve.fn]

end System
end SteinbergForms.Local.LocalThetaSections
