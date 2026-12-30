import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FibreDimension
import Gln.GaussianModel.Ramanujan.Variety.Dimension.TensorPrimes
import Gln.GaussianModel.Ramanujan.Variety.Points.Pullback

noncomputable section
namespace RamanujanBound.Variety
open Function
open scoped TensorProduct

section
variable {k : Type} [CommRing k] (X : Variety k) (I : Ideal X.A) [X.Homog I]

variable {X} in
theorem Map.pt_of_eq {k' : Type} [CommRing k'] {Y : Variety k'} (f : Map Y X) {Q : Ideal Y.A} [Q.IsPrime] {n : ¬ Y.irr ≤ Q} {x : X.Point}
    (h : ∀ a, f.ring a ∈ Q ↔ a ∈ x.ideal) : f.pt (.of Q n) = x :=
  Point.ext_forms fun s => (f.mem_pt s.mem).trans ((mem_core (f.map_mem s.mem)).trans (h _))

theorem ideal_pt_cut (y : (X.cut I).Point) : ((X.cutMap I).pt y).ideal = y.ideal.comap (Ideal.Quotient.mk I) :=
  have : X.Homog (y.ideal.comap (X.cutMap I).ring) := .of_mod <| X.O.homog_of_proj fun g a m => by
    rw [Ideal.mem_comap, ← X.O.proj_comm (X.cut I).O (X.cutMap I).ring injective_id fun _ _ => (X.cutMap I).map_mem]
    exact (X.cut I).O.proj_mem_of_mem (S := y.ideal) m g
  core_eq (I := y.ideal.comap (X.cutMap I).ring)

@[simp] theorem pt_cut_le {y z : (X.cut I).Point} : (X.cutMap I).pt y ≤ (X.cutMap I).pt z ↔ y ≤ z := by
  rw [Point.le_def, ideal_pt_cut, ideal_pt_cut]
  exact Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective _ _

theorem pt_cut_injective : Injective (X.cutMap I).pt := fun _ _ e => ((X.pt_cut_le I).1 e.le).antisymm ((X.pt_cut_le I).1 e.ge)

theorem range_pt_cut : Set.range (X.cutMap I).pt = X.zeros I := by
  refine subset_antisymm (Set.range_subset_iff.2 fun y => (X.cutMap I).le_pt.2 (I.map_quotient_self.trans_le bot_le)) fun x h => ?_
  have : (x.ideal.map (X.cutMap I).ring).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime h
  exact ⟨.of (x.ideal.map (X.cutMap I).ring) fun l => x.relevant fun _ m => (Ideal.mem_quotient_iff_mem h).1 (l (Ideal.mem_map_of_mem _ m)),
    Map.pt_of_eq _ fun _ => Ideal.mem_quotient_iff_mem h⟩

theorem integral_toric [IsDomain k] {σ β G : Type} [Finite σ] [Fintype β] [AddCommGroup G] [DecidableEq G] [IsAddTorsionFree G] (w : σ → G)
    {block : β → Set σ} (h : ∀ b, (block b).Nonempty) : (toric k w block).Integral :=
  have : IsDomain (toric k w block).A := inferInstanceAs (IsDomain (MvPolynomial σ k))
  .of_isDomain <| (Finset.prod_ne_zero_iff (M₀ := Ideal (MvPolynomial σ k))).2 fun b _ e =>
    (h b).elim fun s m => MvPolynomial.X_ne_zero s (Ideal.span_eq_bot.1 e _ ⟨s, m, rfl⟩)

instance [IsDomain k] (σ : Type) [Finite σ] [Nonempty σ] : (space k σ).Integral := integral_toric _ fun _ => Set.univ_nonempty

theorem integral_spaces [IsDomain k] {σ ι : Type} [Finite σ] [Fintype ι] [DecidableEq ι] {b : σ → ι} (h : Surjective b) : (spaces k b).Integral :=
  integral_toric _ h

end

variable {k : Type} [Field k] (X Y : Variety k) (K : Type) [Field K] [Algebra k K]

theorem exists_pt_prod (x : X.Point) (y : Y.Point) : ∃ z, (X.fst Y).pt z = x ∧ (X.snd Y).pt z = y := by
  obtain ⟨Q : Ideal (X.prod Y).A, p : Q.IsPrime, a, b⟩ := Dim.exists_prime_tensor k x.ideal y.ideal
  exact ⟨.of (X := X.prod Y) Q fun l => (p.mul_le.1 l).elim (fun l => x.relevant fun _ m => (a _).1 (l (Ideal.mem_map_of_mem _ m)))
    fun l => y.relevant fun _ m => (b _).1 (l (Ideal.mem_map_of_mem _ m)), Map.pt_of_eq _ a, Map.pt_of_eq _ b⟩

theorem pt_extend_surjective (K : Type) [CommRing K] [Nontrivial K] [Algebra k K] : Surjective (X.extendMap K).pt := fun x => by
  obtain ⟨m, _⟩ := Ideal.exists_maximal K
  obtain ⟨Q, _, -, b⟩ := Dim.exists_prime_tensor k m x.ideal
  exact ⟨.of (X := X.extend K) Q fun l => x.relevant fun _ m => (b _).1 (l (Ideal.mem_map_of_mem _ m)), Map.pt_of_eq _ b⟩

theorem integral_extend [X.Integral] (K : Type) [CommRing K] [Nontrivial K] [Algebra k K] (h : IsDomain (K ⊗[k] (X.A ⧸ X.generic.ideal))) :
    (X.extend K).Integral := by
  have := RingHom.ker_isPrime (Algebra.TensorProduct.map (.id k K) (Ideal.Quotient.mkₐ k X.generic.ideal))
  rw [Algebra.TensorProduct.lTensor_ker _ Ideal.Quotient.mk_surjective] at this
  exact @Integral.of_prime _ _ _ (X.pt_extend_surjective K X.generic).choose _ this <| Ideal.map_le_iff_le_comap.2 fun _ m =>
    (X.extendMap K).mem_torsion (X.extendMap K).ring.toSemilinearMap (X.generic_ideal.le (Ideal.Quotient.eq_zero_iff_mem.1 m))

instance [IsAlgClosed k] [X.Integral] [Y.Integral] : (X.prod Y).Integral := by
  have := Dim.isDomain_tensor k (X.A ⧸ X.generic.ideal) (Y.A ⧸ Y.generic.ideal)
  have := RingHom.ker_isPrime (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k X.generic.ideal) (Ideal.Quotient.mkₐ k Y.generic.ideal))
  rw [Algebra.TensorProduct.map_ker _ _ Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective] at this
  refine @Integral.of_prime _ _ _ (X.exists_pt_prod Y X.generic Y.generic).choose _ this
    (sup_le (Ideal.map_le_iff_le_comap.2 fun _ m => ?_) (Ideal.map_le_iff_le_comap.2 fun _ m => ?_))
  · exact (X.fst Y).mem_torsion (X.fst Y).ring.toSemilinearMap (X.generic_ideal.le (Ideal.Quotient.eq_zero_iff_mem.1 m))
  · exact (X.snd Y).mem_torsion (X.snd Y).ring.toSemilinearMap (Y.generic_ideal.le (Ideal.Quotient.eq_zero_iff_mem.1 m))

instance [IsAlgClosed k] [X.Integral] (K : Type) [CommRing K] [IsDomain K] [Algebra k K] : (X.extend K).Integral :=
  X.integral_extend K (Dim.isDomain_tensor ..)

theorem integral_extend_fractions [X.Integral] (σ : Type) [Algebra (MvPolynomial σ k) K] [IsScalarTower k (MvPolynomial σ k) K]
    [IsFractionRing (MvPolynomial σ k) K] : (X.extend K).Integral := X.integral_extend K (Dim.isDomain_fractions_tensor k _ _ σ)

theorem trdeg_ring [X.Projective] [X.Integral] [IsDomain X.A] : Algebra.trdeg k X.A = (X.dim + Module.finrank ℤ X.G : ℕ) := by
  rw [← dim_generic, ← X.generic.coheight_eq_dim_and_transcendenceDegree_eq.2, ← Dim.trdeg_eq, generic_eq_bot]
  exact (AlgEquiv.quotientBot k X.A).trdeg_eq.symm

theorem dim_space (σ : Type) [Fintype σ] : (space k σ).dim = Fintype.card σ - 1 := by
  cases isEmpty_or_nonempty σ
  · simpa using (dim_le_iff (X := space k σ) (n := 0)).2 fun x => (x.relevant (by simp [space, toric, Set.eq_empty_of_isEmpty])).elim
  have : IsDomain (space k σ).A := inferInstanceAs (IsDomain (MvPolynomial σ k))
  have : Algebra.trdeg k (MvPolynomial σ k) = ((space k σ).dim + Module.finrank ℤ ℤ : ℕ) := (space k σ).trdeg_ring
  rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype, Nat.cast_inj, Module.finrank_self] at this
  omega

theorem dim_spaces {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι} (h : Surjective b) :
    (spaces k b).dim + Fintype.card ι = Fintype.card σ := by
  have := integral_spaces (k := k) h
  have : IsDomain (spaces k b).A := inferInstanceAs (IsDomain (MvPolynomial σ k))
  have : Algebra.trdeg k (MvPolynomial σ k) = ((spaces k b).dim + Module.finrank ℤ (ι → ℤ) : ℕ) := (spaces k b).trdeg_ring
  rwa [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype, Nat.cast_inj, Module.finrank_pi, eq_comm] at this

variable [X.Projective] [Y.Projective]

@[simp] theorem dim_pt_cut (I : Ideal X.A) [X.Homog I] (y : (X.cut I).Point) : ((X.cutMap I).pt y).dim = y.dim :=
  (X.cutMap I).dim_pt_eq_iff.2 fun _ _ e => X.pt_cut_injective I e

theorem dim_cut_le_iff (I : Ideal X.A) [X.Homog I] {n : ℕ} : (X.cut I).dim ≤ n ↔ ∀ x ∈ X.zeros I, x.dim ≤ n := by
  simp only [dim_le_iff, ← range_pt_cut, Set.forall_mem_range, dim_pt_cut]

@[simp] theorem dim_cut_point (x : X.Point) : (X.cut x.ideal).dim = x.dim := by rw [← dim_generic, ← dim_pt_cut, pt_generic_cut]

variable {X} in
theorem Point.exists_independent (x : X.Point) :
    ∃ α : MvPolynomial (Fin (x.dim + Module.finrank ℤ X.G)) k →ₐ[k] X.A, ∀ p, α p ∈ x.ideal → p = 0 := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (X.A ⧸ x.ideal)
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hs.cardinalMk_eq_trdeg.trans (Dim.trdeg_eq k _))
  rw [x.coheight_eq_dim_and_transcendenceDegree_eq.2] at e
  choose l hl using Ideal.Quotient.mkₐ_surjective k x.ideal
  refine ⟨MvPolynomial.aeval fun i => l (e.symm i), fun p m => (hs.1.comp _ e.symm.injective).eq_zero_of_aeval_eq_zero p ?_⟩
  simpa only [MvPolynomial.comp_aeval_apply, hl, comp_def] using show Ideal.Quotient.mkₐ k x.ideal _ = 0 from Ideal.Quotient.eq_zero_iff_mem.2 m

variable {X} in
theorem Point.card_le_of_independent {σ : Type} [Fintype σ] (x : X.Point) (α : MvPolynomial σ k →ₐ[k] X.A) (h : ∀ p, α p ∈ x.ideal → p = 0) :
    Fintype.card σ ≤ x.dim + Module.finrank ℤ X.G := by
  have := trdeg_le_of_injective (x.coords.eval.comp α) ((injective_iff_map_eq_zero _).2 (by simpa using h))
  rwa [x.trdeg_residueField, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype, Nat.cast_le] at this

theorem dim_le_pt_prod (z : (X.prod Y).Point) : z.dim ≤ ((X.fst Y).pt z).dim + ((X.snd Y).pt z).dim := by
  obtain ⟨x, l, mx⟩ := ((X.fst Y).pt z).exists_isMax
  refine (X.fst Y).dim_le_add l fun w a ex => le_add_left (.trans ?_ (Point.dim_anti ((X.snd Y).pt_mono a)))
  obtain ⟨y, l, my⟩ := ((X.snd Y).pt w).exists_isMax
  refine (X.snd Y).dim_le_add (n := 0) l fun u b ey => by_contra fun n => ?_
  obtain ⟨g, pg, gen⟩ := X.exists_polarises_generated
  obtain ⟨h, ph, gen'⟩ := Y.exists_polarises_generated
  obtain ⟨s, hs, ns⟩ := gen x
  obtain ⟨t, ht, nt⟩ := gen' y
  obtain ⟨v, c, m, -⟩ := u.exists_zero ((X.fst Y).form ⟨g, s, hs⟩ * (X.snd Y).form ⟨h, t, ht⟩) (fun v l => by
    filter_upwards [pg.ample ((X.fst Y).pt v) l.1, ph.ample ((X.snd Y).pt v) l.2] with n p q
    convert add_mem ((X.fst Y).mem_cone p) ((X.snd Y).mem_cone q) using 1
    exact Prod.ext (show l.1 + n • (g + 0) = l.1 + n • g + 0 by simp) (show l.2 + n • (0 + h) = 0 + (l.2 + n • h) by simp)) (by omega)
  obtain m | m := v.isPrime.mem_or_mem m
  · exact ns (mx (ex.ge.trans ((X.fst Y).pt_mono (b.trans c))) (((X.fst Y).mem_pt hs).2 m))
  · exact nt (my (ey.ge.trans ((X.snd Y).pt_mono c)) (((X.snd Y).mem_pt ht).2 m))

theorem exists_le_prod {x : X.Point} {y : Y.Point} {z : (X.prod Y).Point} (hx : x ≤ (X.fst Y).pt z) (hy : y ≤ (X.snd Y).pt z) :
    ∃ w ≤ z, (X.fst Y).pt w = x ∧ (X.snd Y).pt w = y ∧ w.dim = x.dim + y.dim := by
  obtain ⟨Q, l, _, e, ind⟩ := Dim.exists_prime_tensor_le k x.ideal y.ideal z.ideal z.isPrime (fun _ m => core_le (X := X) (hx m))
    fun _ m => core_le (X := Y) (hy m)
  let w : (X.prod Y).Point := .of Q fun c => z.relevant (c.trans l)
  have ex : (X.fst Y).pt w = x := Map.pt_of_eq _ e.1
  have ey : (X.snd Y).pt w = y := Map.pt_of_eq _ e.2
  refine ⟨w, core_le.trans l, ex, ey, le_antisymm (ex ▸ ey ▸ dim_le_pt_prod X Y w) ?_⟩
  obtain ⟨α, a⟩ := x.exists_independent
  obtain ⟨β, b⟩ := y.exists_independent
  let E := MvPolynomial.tensorEquivSum k (Fin (x.dim + Module.finrank ℤ X.G)) (Fin (y.dim + Module.finrank ℤ Y.G)) k
  have := E.toMulEquiv.isDomain
  have := w.card_le_of_independent ((Algebra.TensorProduct.map α β).comp E.symm.toAlgHom) fun p m =>
    (map_eq_zero_iff _ E.symm.injective).1 (ind α β a b _ (core_le (X := X.prod Y) m))
  rw [show Module.finrank ℤ (X.prod Y).G = _ from Module.finrank_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
  omega

theorem dim_prod [Nonempty X.Point] [Nonempty Y.Point] : (X.prod Y).dim = X.dim + Y.dim := by
  refine le_antisymm (dim_le_iff.2 fun z => (dim_le_pt_prod X Y z).trans (add_le_add (Point.dim_le _) (Point.dim_le _))) ?_
  obtain ⟨x, hx⟩ := X.exists_dim_eq
  obtain ⟨y, hy⟩ := Y.exists_dim_eq
  obtain ⟨z, a, b⟩ := X.exists_pt_prod Y x y
  obtain ⟨w, -, -, -, e⟩ := exists_le_prod X Y a.ge b.ge
  exact hx ▸ hy ▸ e ▸ w.dim_le

theorem dim_le_pt_extend (z : (X.extend K).Point) : z.dim ≤ ((X.extendMap K).pt z).dim := not_lt.1 fun l => by
  obtain ⟨h, hh⟩ := X.exists_ample
  obtain ⟨n, n0, s, hs, H⟩ := hh.exists_forms (isClosed_Ici (a := (X.extendMap K).pt z)) fun _ l => Nat.lt_succ_of_le (Point.dim_anti l)
  obtain ⟨w, l, m, -⟩ := z.exists_zero_of_ample (fun i => (X.extendMap K).form ⟨_, _, (hs i).1⟩)
    (fun _ => (hh.nsmul n0).comap (X.extendMap K) surjective_id) (by simpa)
  exact (H _ ((X.extendMap K).pt_mono l)).elim fun i n => n (((X.extendMap K).mem_pt (hs i).1).2 (m i))

theorem exists_le_extend {x : X.Point} {z : (X.extend K).Point} (h : x ≤ (X.extendMap K).pt z) :
    ∃ w ≤ z, (X.extendMap K).pt w = x ∧ w.dim = x.dim := by
  obtain ⟨Q, l, _, e, ind⟩ := Dim.exists_prime_tensor_le k (⊥ : Ideal K) x.ideal z.ideal z.isPrime (by simp) fun _ m => core_le (X := X) (h m)
  let w : (X.extend K).Point := .of Q fun c => z.relevant (c.trans l)
  have ex : (X.extendMap K).pt w = x := Map.pt_of_eq _ e.2
  refine ⟨w, core_le.trans l, ex, le_antisymm (ex ▸ dim_le_pt_extend X K w) ?_⟩
  obtain ⟨β, b⟩ := x.exists_independent
  let E := MvPolynomial.algebraTensorAlgEquiv (σ := Fin (x.dim + Module.finrank ℤ X.G)) k K
  have := E.toMulEquiv.isDomain
  have := w.card_le_of_independent ((Algebra.TensorProduct.map (.id K K) β).comp E.symm.toAlgHom) fun p m =>
    (map_eq_zero_iff _ E.symm.injective).1 (ind (.id k K) β (by simp) b _ (core_le (X := X.extend K) m))
  exact Nat.le_of_add_le_add_right ((Fintype.card_fin _).ge.trans this)

@[simp] theorem dim_extend : (X.extend K).dim = X.dim := by
  refine le_antisymm (dim_le_iff.2 fun z => (dim_le_pt_extend X K z).trans (Point.dim_le _)) (dim_le_iff.2 fun x => ?_)
  obtain ⟨w, -, -, e⟩ := exists_le_extend X K (X.pt_extend_surjective K x).choose_spec.ge
  exact e ▸ w.dim_le

end RamanujanBound.Variety
