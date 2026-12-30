import Gln.GaussianModel.Foundations.Lines.PolynomialModel.TensorPower
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import Gln.GaussianModel.Foundations.Laurent.Limits.UltrapowerScalars

noncomputable section
namespace GaussianFoundations.Laurent.Example
open Function Filter Topology Lin.Sub
open Lines.Example (Local exists_local mod)
variable (K : Type) [Field K]

abbrev FiniteSiteMatrices := Op (Lines.Example.lin K Bool)

variable {K} (S : Finset Site)

theorem exists_onSites (m : Module.End K ((S → Bool) → K)) :
    ∃ x : FiniteSiteMatrices K, Lies S x ∧ ∀ f η, x f η = m (fun σ => f (updateFinset η S σ)) (S.restrict η) := by
  let a : Module.End K ((Site → Bool) → K) := .pi fun η => .proj (S.restrict η) ∘ₗ m ∘ₗ .funLeft K K (updateFinset η S)
  have k (f : (Site → Bool) → K) ω η : a (fun ξ => f (S.piecewise ξ ω)) η = a f (S.piecewise η ω) :=
    congrArg₂ (m ·) (funext fun σ => congrArg f (by ext; simp +contextual [Finset.piecewise, updateFinset]; grind)) (by ext; simp)
  have l : Local S (LinearMap.eqLocus (a ∘ₗ .proj (.inl ())) (.proj (Sum.inr ()))) := fun v =>
    ⟨fun h ω => funext fun η => (k ..).trans (congrFun h _), fun h => funext fun η => by
      simpa [Finset.piecewise_same] using (k (v (.inl ())) η η).symm.trans (congrFun (h η) η)⟩
  have r v w : l.sub.Rel v w ↔ a (v ()) = w () := .rfl
  let x : FiniteSiteMatrices K := ⟨a.toAddMonoidHom, l.sub, fun v w => (r v w).trans (unit_fun_eq (v := a ∘ v)).symm⟩
  have e : x.graph = l.sub := rel_ext fun _ _ => Op.rel_graph
  exact ⟨x, Op.lies_iff.2 (e ▸ Local.on l), fun _ _ => rfl⟩

def onSites : Module.End K ((S → Bool) → K) →+* FiniteSiteMatrices K :=
  have e m := (exists_onSites (K := K) S m).choose_spec.2
  .mk' ⟨⟨fun m => (exists_onSites S m).choose, Op.ext fun _ => funext fun _ => (e ..).trans (by simp [updateFinset_restrict]; rfl)⟩,
    fun _ _ => Op.ext fun _ => funext fun _ => by rw [Op.mul_apply]; simp only [e]; simp [restrict_updateFinset, updateFinset_updateFinset_of_subset]⟩
    fun _ _ => Op.ext fun _ => funext fun _ => (e ..).trans (congrArg₂ (· + ·) (e ..) (e ..)).symm

theorem onSites_apply (m) (f : (Site → Bool) → K) (η) : onSites S m f η = m (fun σ => f (updateFinset η S σ)) (S.restrict η) :=
  (exists_onSites S m).choose_spec.2 ..

theorem onSites_surjective (x : FiniteSiteMatrices K) : ∃ S m, onSites S m = x := by
  obtain ⟨S, l⟩ := exists_local x.graph
  have r {v} : v ∈ mod x.graph ↔ x (v (.inl ())) = v (.inr ()) := by rw [← Sum.elim_comp_inl_inr v]; exact Op.rel_graph
  have k f := (r (v := Sum.elim (fun _ => f) fun _ => x f)).2 rfl
  let a : Module.End K ((Site → Bool) → K) := ⟨⟨x, map_add x⟩, fun c f => r.1 (Submodule.smul_mem _ c (k f))⟩
  refine ⟨S, .funLeft K K (updateFinset (⊥ : Site → Bool) S) ∘ₗ a ∘ₗ .funLeft K K S.restrict, Op.ext fun f => funext fun η => (onSites_apply ..).trans ?_⟩
  have u (ξ ω : Site → Bool) : updateFinset ω S (S.restrict ξ) = S.piecewise ξ ω := by ext; simp [updateFinset, Finset.piecewise]
  change x (fun ξ => f (updateFinset η S (S.restrict ξ))) _ = _
  simp only [u]
  exact (congrFun (r.1 ((l _).1 (k f) η)) _).trans (by simp [Finset.piecewise_same])

def scalarMatrix : K →+* FiniteSiteMatrices K := (onSites ∅).comp (algebraMap _ _)

@[simp] theorem smul_scalarMatrix (g : Sym) (c : K) : g • scalarMatrix c = scalarMatrix c := (exists_onSites ∅ _).choose_spec.1.fixed (by simp)

theorem matrix_algebraic (x : FiniteSiteMatrices K) : ∃ P : Polynomial K, P ≠ 0 ∧ P.eval₂ scalarMatrix x = 0 := by
  obtain ⟨S, m, rfl⟩ := onSites_surjective x
  obtain ⟨P, o, e⟩ := IsIntegral.of_finite K m
  have : scalarMatrix = (onSites S).comp (algebraMap K _) := RingHom.ext fun c => Op.ext fun f => funext fun η =>
    (onSites_apply ..).trans (.trans (by simp [updateFinset_restrict]) (onSites_apply ..).symm)
  exact ⟨P, o.ne_zero, by rw [this, ← P.hom_eval₂, e, map_zero]⟩

theorem matrix_rank_add {e f : FiniteSiteMatrices K} (i : e * e = e) (j : f * f = f) (p : e * f = 0) (q : f * e = 0) : ‖e + f‖ = ‖e‖ + ‖f‖ := by
  have : e.range ⊓ f.range = ⊥ := bot_unique fun v ⟨a, b⟩ => unit_fun_eq.2 <| by
    rw [← (Op.mem_range_idem i).1 a, ← (Op.mem_range_idem j).1 b, ← Op.mul_apply, p]; rfl
  simpa [this, ← Op.range_add i j p q] using rk_sup_add_inf e.range f.range

variable (K) in
theorem matrix_fraction : ∃ x : FiniteSiteMatrices K, 0 < ‖x‖ ∧ ‖x‖ < 1 := by
  let s := (default : Frame) 0
  let x := onSites {s} (Algebra.lmul K _ fun σ => if σ ⟨s, by simp⟩ then 1 else 0)
  have e f η : x f η = if η s then f η else 0 := (onSites_apply ..).trans (by split_ifs <;> simp [updateFinset_restrict, *])
  have i : x * x = x := Op.ext fun f => funext fun η => by rw [Op.mul_apply, e, e]; grind
  have p (y : FiniteSiteMatrices K) η (h : y 1 η ≠ 0) : 0 < ‖y‖ := (rk_nonneg _).lt_of_ne' fun z =>
    h (congrFun₂ ((rk_eq_zero.1 z).le (x := fun _ => y 1) (Op.mem_range.2 ⟨_, rfl⟩)) () η)
  have r := matrix_rank_add (f := 1 - x) i (by simp [mul_sub, sub_mul, i]) (by simp [mul_sub, i]) (by simp [sub_mul, i])
  rw [add_sub_cancel, show ‖(1 : FiniteSiteMatrices K)‖ = 1 by simp [← Op.rk_range]] at r
  exact ⟨x, p x ⊤ (by rw [e]; exact one_ne_zero), by linarith [p (1 - x) ⊥ (show 1 - x 1 ⊥ ≠ 0 by rw [e]; simp)]⟩

theorem matrix_swap {g : Sym} {T : Set Site} (f : ∀ s ∈ T, g s = s) (x : ℕ → FiniteSiteMatrices K) (k : ℕ) :
    ∃ θ : FiniteSiteMatrices K, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n < k, θ * x n = g • x n * θ := by
  obtain ⟨_, p, o, e⟩ := Lines.Example.exists_swap g (sigma fun n : Fin k => (x n).graph) (on_univ _)
  obtain ⟨θ, u, rfl⟩ := Op.exists_unit p
  rw [← Op.turnEmb_apply u, Lax.map_sigma, Lax.map_sigma, ← dist_eq_zero, dist_sigma, Finset.sum_eq_zero_iff_of_nonneg (by simp)] at e
  exact ⟨θ, u, (Op.lies_iff.2 o).mono fun s m r => m.2 (f s r), fun n l => (Op.turn_graph u).1 (by simpa using e ⟨n, l⟩)⟩

local notation "𝒰" => hyperfilter ℕ

variable (K) in
abbrev Germs := Germ (𝒰 : Filter ℕ) (FiniteSiteMatrices K)

instance : MulSemiringAction Sym (ℕ → FiniteSiteMatrices K) where
  smul_one g := funext fun _ => smul_one g
  smul_mul g _ _ := funext fun _ => smul_mul' g _ _

instance : MulSemiringAction Sym (Germs K) where
  smul_one g := congrArg Germ.const (smul_one g)
  smul_mul g x y := Germ.inductionOn₂ x y fun _ _ => congrArg Germ.ofFun (funext fun _ => smul_mul' g _ _)

def germRank (x : Germs K) : ℝ := x.liftOn (fun x => limUnder (𝒰).1 (norm ∘ x)) fun _ _ e => congrArg lim (Filter.map_congr (e.fun_comp norm))

theorem tendsto_germRank (x : ℕ → FiniteSiteMatrices K) : Tendsto (‖x ·‖) 𝒰 (𝓝 (germRank (x : Germs K))) :=
  tendsto_nhds_limUnder <| (isCompact_Icc (a := 0) (b := 1)).ultrafilter_le_nhds' ((𝒰).map (‖x ·‖))
    (univ_mem' (f := (𝒰).1) fun i => ⟨rk_nonneg _, by simpa using rk_nonneg (x i).ker⟩) |>.imp fun _ => And.right

theorem germRank_eq {x : ℕ → FiniteSiteMatrices K} {r} (h : Tendsto (‖x ·‖) 𝒰 (𝓝 r)) : germRank (x : Germs K) = r := tendsto_nhds_unique (tendsto_germRank x) h

theorem exists_apart_terms {x y : Germs K} (h : x ⫫ y) : ∃ u v : ℕ → FiniteSiteMatrices K, x = u ∧ y = v ∧ ∀ i, u i ⫫ v i := by
  obtain ⟨u⟩ := x; obtain ⟨v⟩ := y
  obtain ⟨g, e, a⟩ := h.exists_copy u
  obtain ⟨k, f, b⟩ := a.symm.exists_copy v
  exact ⟨g • u, k • v, e.symm, f.symm, fun i => (b.apply i).symm.apply i⟩

variable (K) in
def preField : PreField (Germs K) := have t := tendsto_germRank (K := K); {
  rank := germRank
  one := germRank_eq (x := 1) (by simp [← Op.rk_range])
  add_le x y := Germ.inductionOn₂ x y fun x y => le_of_tendsto_of_tendsto' (t (x + y)) ((t x).add (t y)) fun _ => (rk_mono Op.range_add_le).trans (rk_sup_le ..)
  mul_le_left x y := Germ.inductionOn₂ x y fun x y => le_of_tendsto_of_tendsto' (t (x * y)) (t x) fun _ => rk_mono Op.range_mul_le
  mul_le_right x y := Germ.inductionOn₂ x y fun x y => le_of_tendsto_of_tendsto' (t (x * y)) (t y) fun i => by
    simpa only [Op.rk_ker, sub_le_sub_iff_left] using! rk_mono (show (y i).ker ≤ (x i * y i).ker from fun _ h =>
      Op.mem_ker.2 (by rw [Op.mul_apply, Op.mem_ker.1 h, map_zero]))
  add {e f} := Germ.inductionOn₂ e f fun e f a b c d => germRank_eq (x := e + f) <| ((t e).add (t f)).congr' <| by
    filter_upwards [Germ.coe_eq.1 a, Germ.coe_eq.1 b, Germ.coe_eq.1 c, Germ.coe_eq.1 d] with i a b c d using (matrix_rank_add a b c d).symm
  regular x ε p := by
    have r (x : FiniteSiteMatrices K) : ∃ y, x * y * x = x := by
      obtain ⟨S, m, rfl⟩ := onSites_surjective x
      obtain ⟨a, e⟩ := m.rangeRestrict.exists_rightInverse_of_surjective m.range_rangeRestrict
      obtain ⟨b, rfl⟩ := a.exists_extend
      exact ⟨onSites S b, by simp only [← map_mul]; congr 1; exact LinearMap.ext fun v => congr(($e (m.rangeRestrict v)).1)⟩
    choose f e using r
    obtain ⟨y, e⟩ : ∃ y, x * y * x = x := x.inductionOn fun x => ⟨↑(f ∘ x), congrArg Germ.ofFun (funext fun _ => e _)⟩
    refine ⟨y * x * y, by linear_combination (norm := noncomm_ring) y * e * (y * x * y + y), ?_⟩
    simp only [← mul_assoc, e, sub_self]; exact (germRank_eq (x := 0) (by simp [← Op.rk_range])).trans_lt p
  lies x := x.inductionOn fun x => (Nominal.lies x).of fun _ => congrArg Germ.ofFun
  commute h := by
    obtain ⟨u, v, rfl, rfl, a⟩ := exists_apart_terms h
    exact congrArg Germ.ofFun (funext fun i => (Op.tensor (a i)).1)
  tensor _ _ h := by
    obtain ⟨u, v, rfl, rfl, a⟩ := exists_apart_terms h
    exact germRank_eq (x := u * v) (((t u).mul (t v)).congr fun i => (Op.tensor (a i)).2.symm)
  exists_fraction := let ⟨x, h⟩ := matrix_fraction K; ⟨↑fun _ : ℕ => x, by rwa [germRank_eq tendsto_const_nhds]⟩
  swaps g T x _ f := by
    choose u e using fun n => Quot.exists_rep (x n)
    choose θ j l k using fun i => matrix_swap f (u · i) i
    exact ⟨θ, (Pi.isUnit_iff.2 j).map (Germ.coeRingHom _), (lies_pi.2 l).of fun _ => congrArg Germ.ofFun, fun n => e n ▸
      Germ.coe_eq.2 (Nat.hyperfilter_le_atTop ((eventually_gt_atTop n).mono (k · n)))⟩ }

variable (K) in
abbrev Matrices : Type := (preField K).Completion

def ofSeq : (ℕ → FiniteSiteMatrices K) →+* Matrices K := (preField K).of.comp (Germ.coeRingHom _)

theorem ofSeq_smul (g : Sym) (x : ℕ → FiniteSiteMatrices K) : ofSeq (g • x) = g • ofSeq x := (preField K).of_smul g x
theorem rank_ofSeq (x : ℕ → FiniteSiteMatrices K) : ‖ofSeq x‖ = germRank (x : Germs K) := (preField K).rank_of x

def ofNumbers : (ℕ → K) →+* Scalar (Matrices K) := (ofSeq.comp (scalarMatrix.compLeft ℕ)).codRestrict (lying _ ∅) fun _ =>
  Lies.of_fixed fun g => (ofSeq_smul ..).symm.trans (congrArg _ (funext fun _ => smul_scalarMatrix g _))

theorem mem_range_of_near [IsAlgClosed K] {F : Type} [OpField F] {d : FiniteSiteMatrices K →+* F} {ω : K →+* Scalar F} (c : (algebraMap _ F).comp ω = d.comp scalarMatrix)
    (x r) (h : ‖d x - algebraMap _ F r‖ < 1) : ∃ c, ω c = r := by
  obtain ⟨P, z, e⟩ := matrix_algebraic x
  refine (IsAlgClosed.splits P).mem_range_of_isRoot z (by_contra fun n => h.not_ge ?_)
  obtain ⟨Q, f⟩ := (P.map ω).X_sub_C_dvd_sub_C_eval (a := r)
  have : (P.map ω).aeval (d x) = 0 := by rw [Polynomial.aeval_def, P.eval₂_map, c, ← P.hom_eval₂, e, map_zero]
  apply_fun (‖·.aeval (d x)‖) at f
  simp only [map_sub, map_mul, this, zero_sub, norm_neg, Polynomial.aeval_C, Polynomial.aeval_X, rank_scalar n] at f
  exact f.trans_le (rank_mul_le_left ..)

theorem ofNumbers_surjective [IsAlgClosed K] : Surjective (ofNumbers (K := K)) := fun s => by
  obtain ⟨d, ω, c, a, b⟩ : ∃ (d : FiniteSiteMatrices K →+* Matrices K) (ω : K →+* Scalar (Matrices K)), (algebraMap _ _).comp ω = d.comp scalarMatrix ∧
      (∀ (g : Sym) x, d (g • x) = g • d x) ∧ ∀ x, ‖d x‖ = ‖x‖ :=
    ⟨ofSeq.comp (Pi.constRingHom ..), ofNumbers.comp (Pi.constRingHom ..), rfl, fun g x => ofSeq_smul g fun _ => x,
      fun x => (rank_ofSeq fun _ => x).trans (germRank_eq tendsto_const_nhds)⟩
  have dense : DenseRange (ofSeq (K := K)) := (preField K).denseRange_of.mono (Set.range_subset_iff.2 fun x => x.inductionOn fun x => ⟨x, rfl⟩)
  obtain ⟨j, e⟩ := OpHom.exists_extension dense ofSeq_smul ((UltraPower.mk 𝒰).comp (d.compLeft ℕ)) (fun g x => by simp [RingHom.compLeft, comp_def, a])
    fun x => by rw [rank_ofSeq, germRank_eq]; simpa [b] using UltraPower.tendsto_rank 𝒰 (d.compLeft ℕ x)
  obtain ⟨r, q⟩ := UltraPower.mkScalar_surjective 𝒰 (j.scalar s)
  obtain ⟨x, l⟩ := dense.exists_dist_lt (algebraMap _ _ s) one_pos
  rw [dist_comm, dist_eq_norm, ← j.rank_map, map_sub, e, ← j.algebraMap_scalar, ← q, UltraPower.algebraMap_mkScalar, RingHom.comp_apply, ← map_sub] at l
  choose! f k using mem_range_of_near c
  refine ⟨fun i => f (x i) (r i), j.scalar.injective (Subtype.ext ((e _).trans ?_))⟩
  rw [← q]
  exact UltraPower.mk_congr 𝒰 (((UltraPower.tendsto_rank 𝒰 _).eventually_lt_const l).mono fun i h =>
    congr($c _).symm.trans (congrArg (algebraMap _ _) (k (x i) (r i) h)))

end GaussianFoundations.Laurent.Example
